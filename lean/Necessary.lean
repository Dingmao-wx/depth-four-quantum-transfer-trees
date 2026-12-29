import Branch
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Necessary phase conditions from unit amplitude, including the global phase. -/
noncomputable section
namespace Branch
open Matrix V
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj] (τ : ℝ)

theorem transposeWalk : (walk (normalized G) τ)ᵀ = walk (normalized G) τ := by
  have h : (normalized G)ᵀ = normalized G := by
    ext i j
    simp only [normalized, transpose_apply, of_apply, G.adj_comm (v := j), mul_comm]
  unfold walk
  rw [← Matrix.exp_transpose, transpose_smul, transpose_sub, transpose_one, h]

theorem unitWalk : (walk (normalized G) τ)ᴴ * walk (normalized G) τ = 1 := by
  have h : (normalized G)ᴴ = normalized G := by
    ext i j
    by_cases hij : G.Adj i j
    · simp [normalized, hij, hij.symm, rootDeg, Complex.star_def, mul_comm]
    · have hji : ¬ G.Adj j i := fun h => hij h.symm
      simp [normalized, hij, hji]
  let A := (-Complex.I * (τ:ℂ)) • (1 - normalized G)
  have ha : Aᴴ = -A := by
    unfold A
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one, h]
    simp [Complex.star_def]
  unfold walk
  rw [← Matrix.exp_conjTranspose, ha, ← Matrix.exp_add_of_commute ℂ (-A) A
    (Commute.refl A).neg_left, neg_add_cancel, NormedSpace.exp_zero]

theorem rowTransfer {U : Matrix ι ι ℂ} {i j : ι} (hs : Uᵀ = U)
    (hu : Uᴴ * U = 1) (h : ‖U j i‖ = 1) (v : ι → ℂ) :
    (U *ᵥ v) i = U j i * v j := by
  have e := congrArg (fun M : Matrix ι ι ℂ => M i i) hu
  simp only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.conj_mul',
    one_apply_eq] at e
  have hsum : ∑ k, ‖U k i‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    push_cast
    exact e
  have hzero : ∑ k ∈ Finset.univ.erase j, ‖U k i‖ ^ 2 = 0 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hsum, h]
    norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖U k i‖)).mp hzero
  have hsym (k : ι) : U i k = U k i := by
    exact congrArg (fun M : Matrix ι ι ℂ => M k i) hs
  unfold mulVec dotProduct
  change ∑ k, U i k * v k = _
  rw [Finset.sum_eq_single j, hsym]
  · intro k hk hne
    have hk0 := hz k (Finset.mem_erase.mpr ⟨hne,hk⟩)
    have zero : U k i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hk0)
    rw [hsym, zero, zero_mul]
  · simp

variable {q r s t : ℕ}

theorem phase_of_mode {d : ℂ} {v : V q r s t → ℂ} (h : ‖walk (N q r s t) τ b a‖ = 1)
    (hm : N q r s t *ᵥ v = d • v) (he : v b = v a) (hn : v a ≠ 0) :
    resonant τ d := by
  have row := rowTransfer (transposeWalk (tree q r s t) τ) (unitWalk _ τ) h
  let c := -Complex.I * (τ:ℂ)
  have mode {z : ℂ} {f : V q r s t → ℂ} (hf : N q r s t *ᵥ f = z • f) :
      Complex.exp (c*(1-z)) * f a = walk (N q r s t) τ b a * f b := by
    have hw : walk (N q r s t) τ *ᵥ f = Complex.exp (c*(1-z)) • f := by
      apply exp_on_vector
      rw [smul_mulVec_assoc, sub_mulVec, one_mulVec, hf]
      unfold c
      module
    exact (congrFun hw a).symm.trans (row f)
  have anti := mode (z := 0) (f := basis a - basis b) (by rw [pairDiff, zero_smul])
  simp [basis, Pi.single_apply] at anti
  have e := mode hm
  rw [he, show c*(1-d) = c + τ*d*Complex.I by unfold c; ring, Complex.exp_add] at e
  have ef := mul_right_cancel₀ hn e
  unfold resonant
  apply mul_left_cancel₀ (Complex.exp_ne_zero c)
  rw [ef, mul_neg, mul_one, anti, neg_neg]

theorem multiple_of_phase {n : ℕ} (hn : 0 < n) (ht : 0 < τ)
    (h : resonant τ (freq n)) : ∃ m : ℕ, 0 < m ∧ τ = (n:ℝ) * m * Real.pi := by
  unfold resonant freq at h
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k,hk⟩ := h
  let r : ℤ := 2*k+1
  have hr : τ = (n:ℝ) * r * Real.pi := by
    apply Complex.ofReal_injective
    unfold r
    push_cast
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    apply mul_right_cancel₀ Complex.I_ne_zero
    field_simp at hk
    linear_combination hk
  have rp : 0 < (r:ℝ) := by
    by_contra! er
    have : (n:ℝ) * r * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) er) Real.pi_pos.le
    exact (not_le_of_gt ht) (hr.trans_le this)
  have rp' : 0 < r := by exact_mod_cast rp
  refine ⟨r.toNat, by omega, ?_⟩
  rw [hr, ← Int.cast_natCast r.toNat, Int.toNat_of_nonneg rp'.le]
end Branch
