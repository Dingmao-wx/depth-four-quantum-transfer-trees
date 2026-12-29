import Recursion
/-! Exact transfer test expressed using only the branch counts and a scalar recurrence. -/
noncomputable section
namespace Branch.Depth
open Matrix SimpleGraph
variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Two leaves form cell zero. The center is cell one, and the last cell is h+1.
The partition of each neighbor set specifies the numbers of edges in both directions. -/
structure Layers (G : SimpleGraph ι) [DecidableRel G.Adj] (h : ℕ) (b : ℕ → ℕ)
    (a a' : ι) where
  pos : 0 < h
  param : Positive h b
  distinct : a ≠ a'
  level : ι → Cells h
  leaves : ∀ v, level v = idx h 0 ↔ v = a ∨ v = a'
  twins : ∀ v, G.Adj v a ↔ G.Adj v a'
  parts : ∀ v, ∃ L R : Finset ι, Disjoint L R ∧ G.neighborFinset v = L ∪ R ∧
    L.card = up (level v).val ∧ R.card = down h b (level v).val ∧
    (∀ w ∈ L, level w = idx h ((level v).val - 1)) ∧
    (∀ w ∈ R, level w = idx h ((level v).val + 1))

namespace Layers
variable {G : SimpleGraph ι} [DecidableRel G.Adj] {h : ℕ} {b : ℕ → ℕ} {a a' : ι}
variable (T : Layers G h b a a')

lemma degree (v : ι) : G.degree v = up (T.level v).val + down h b (T.level v).val := by
  obtain ⟨L,R,hd,he,hL,hR,_⟩ := T.parts v
  rw [← card_neighborFinset_eq_degree, he, Finset.card_union_of_disjoint hd, hL, hR]

lemma root (v : ι) (hv : T.level v = idx h 0) : rootDeg G v = 1 := by
  simp [rootDeg, T.degree, hv, idx, up, down]

include T in
lemma diff : normalized G *ᵥ (basis a - basis a') = 0 := by
  have ha := T.root a ((T.leaves a).mpr (.inl rfl))
  have ha' := T.root a' ((T.leaves a').mpr (.inr rfl))
  funext v
  rw [mulVec_sub, basis, basis, mulVec_single, mulVec_single]
  simp [normalized, ha, ha', T.twins v]

def liftState : (Cells h → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun f v := rootDeg G v * f (T.level v)
  map_add' f g := by funext v; simp [mul_add]
  map_smul' r f := by funext v; simp; ring

lemma liftSum : T.liftState (basis (idx h 0)) = basis a + basis a' := by
  have ha := T.root a ((T.leaves a).mpr (.inl rfl))
  have ha' := T.root a' ((T.leaves a').mpr (.inr rfl))
  funext v
  by_cases x : v = a
  · subst v
    simp [liftState, basis, Pi.single_apply, T.leaves, T.distinct, ha]
  by_cases y : v = a'
  · subst v
    simp [liftState, basis, Pi.single_apply, T.leaves, T.distinct.symm, ha']
  simp [liftState, basis, Pi.single_apply, T.leaves, x,y]

lemma neighbor_sum (f : Cells h → ℂ) (v : ι) :
    (∑ w ∈ G.neighborFinset v, f (T.level w)) =
    ((up (T.level v).val : ℂ) * f (idx h ((T.level v).val-1)) +
     (down h b (T.level v).val : ℂ) * f (idx h ((T.level v).val+1))) := by
  obtain ⟨L,R,hd,he,hL,hR,lp,rp⟩ := T.parts v
  rw [he, Finset.sum_union hd]
  congr 1
  · rw [Finset.sum_congr (s₂:=L) (g:=fun _ => f (idx h ((T.level v).val-1))) rfl
      (fun w hw => congrArg f (lp w hw)), Finset.sum_const, hL, nsmul_eq_mul]
  · rw [Finset.sum_congr (s₂:=R) (g:=fun _ => f (idx h ((T.level v).val+1))) rfl
      (fun w hw => congrArg f (rp w hw)), Finset.sum_const, hR, nsmul_eq_mul]

lemma intertwine (f : Cells h → ℂ) :
    normalized G *ᵥ T.liftState f = T.liftState (quotient h b f) := by
  have hn (w : ι) : rootDeg G w ≠ 0 := by
    unfold rootDeg
    rw [Complex.ofReal_ne_zero, T.degree]
    exact (Real.sqrt_pos.mpr (by exact_mod_cast denom_pos h b (T.level w).val)).ne'
  funext v
  have hsq : rootDeg G v ^ 2 = (up (T.level v).val : ℂ)+down h b (T.level v).val := by
    unfold rootDeg
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), T.degree]
    push_cast
    rfl
  calc
    _ = (rootDeg G v)⁻¹ * ∑ w ∈ G.neighborFinset v, f (T.level w) := by
      rw [neighborFinset_eq_filter, Finset.sum_filter, Finset.mul_sum]
      unfold mulVec dotProduct
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases e : G.Adj v w
      · simp only [normalized, of_apply, e, if_true, liftState, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [mul_assoc, inv_mul_cancel_left₀ (hn w)]
      · simp [normalized, e]
    _ = _ := by
      rw [T.neighbor_sum]
      change _ = rootDeg G v * (quotient h b f (T.level v))
      simp only [quotient, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hsq]
      field_simp [hn]
      ring

include T in
theorem transfer_iff (τ : ℝ) :
    ‖walk (normalized G) τ a' a‖ = 1 ↔
      ∀ z : ℂ, boundary h b z = 0 → resonant τ z := by
  have ha := (T.leaves a).mpr (.inl rfl)
  have ha' := (T.leaves a').mpr (.inr rfl)
  constructor
  · intro H z hz
    obtain ⟨f,hn,hf⟩ := (mode_iff T.pos T.param z).mpr hz
    apply necessary_mode (v := T.liftState f) T.distinct T.diff H
    · rw [T.intertwine, hf, map_smul]
    · simp [liftState, T.root a ha, T.root a' ha', ha, ha']
    · simpa [liftState, T.root a ha, ha] using first_ne T.param hf hn
  · intro H
    have H' (d : ℂ) (hd : Mode (quotient h b) d) := H d ((mode_iff T.pos T.param d).mp hd)
    exact quotient_transfer _ _ T.intertwine T.diff _ T.liftSum (H' 1 (one_mode _ _)) H'

include T in
theorem odd_impossible (ho : Odd h) (τ : ℝ) :
    ‖walk (normalized G) τ a' a‖ ≠ 1 := by
  intro e
  have hz : boundary h b 0 = 0 := by
    obtain ⟨k,hk⟩ := ho
    unfold boundary
    rw [hk, odd_zero]
    simp
  have he := (T.transfer_iff τ).mp e 0 hz
  norm_num [resonant] at he

end Layers
end Branch.Depth
