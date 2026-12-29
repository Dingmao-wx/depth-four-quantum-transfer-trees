import Necessary
/-! The least positive transfer time for the Pell sequence. -/
noncomputable section
namespace Branch
open Matrix V
variable {q r s t : ℕ}

lemma exposed {d e : ℂ} (hr : 0 < r) (hs : 0 < s)
    (sum : d^2 + e^2 = traceTerm (A q) (B r) (B s) (B t))
    (prod : d^2 * e^2 = detTerm (A q) (B r) (B s) (B t)) :
    e^2 ≠ A q * (1-B r) := by
  have h₁ : A q ≠ 0 := div_ne_zero two_ne_zero (ne_add2 q)
  have h₂ (i : ℕ) (hi : 0 < i) : 1-B i ≠ 0 := by
    unfold B
    have hi' : (i:ℂ) ≠ 0 := by exact_mod_cast hi.ne'
    field_simp [ne_add1]
    simpa using hi'
  intro he
  unfold traceTerm at sum
  unfold detTerm at prod
  rw [he] at sum prod
  have hd : d^2 = B s * (1-B t) := by
    apply mul_right_cancel₀ (mul_ne_zero h₁ (h₂ r hr))
    rw [prod]
    ring
  rw [hd] at sum
  have hn : B r * (1-B s) ≠ 0 := mul_ne_zero (div_ne_zero one_ne_zero (ne_add1 _)) (h₂ s hs)
  apply hn
  linear_combination -sum

lemma forced {τ : ℝ} {d e : ℂ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (sum : d^2 + e^2 = traceTerm (A q) (B r) (B s) (B t))
    (prod : d^2 * e^2 = detTerm (A q) (B r) (B s) (B t))
    (hd : d ≠ 0) (h : ‖walk (N q r s t) τ b a‖ = 1) : resonant τ d := by
  let M := N q r s t
  let f := shift M (1^2) (shift M (e^2) (E 1 0 0))
  have hf : M *ᵥ M *ᵥ f = d^2 • f := by
    apply sub_eq_zero.mp
    change shift M (d^2) (shift M (1^2) (shift M (e^2) _)) = 0
    rw [shift_comm]
    exact annihilate _ _ sum prod
  apply phase_of_mode τ (v := M *ᵥ f + d • f) h
  · change M *ᵥ _ = _
    rw [mulVec_add, mulVec_smul, hf]
    module
  · simp only [f, M, shift, actE, actO, Esub]
    simp only [Pi.add_apply, Pi.smul_apply, E, O, scaled, levels, rootDeg, deg, valency]
  · have hn := exposed hr hs sum prod
    have ha : 1-A q ≠ 0 := by
      have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      unfold A
      field_simp [ne_add2]
      simpa using hq'
    have ev : (M *ᵥ f + d • f) a = d * ((1-A q)*(e^2-A q*(1-B r))) := by
      simp only [f, M, shift, actE, actO, Esub]
      simp only [Pi.add_apply, Pi.smul_apply, E, O, scaled, levels, rootDeg, deg, valency]
      simp [hd]
      ring
    rw [ev]
    exact mul_ne_zero hd (mul_ne_zero ha (sub_ne_zero.mpr hn))

lemma Seed.coprime {x y : ℕ} (p : Seed x y) : Nat.Coprime x (9*y) := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  let g := Nat.gcd x (9*y)
  have h₁ : g ∣ 280*x^2 := by
    rw [sq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
  have h₂ : g ∣ 279*y^2 := by
    rw [show 279*y^2 = 9*y*(31*y) by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  rw [p.eqn] at h₁
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right h₂).mpr h₁)

theorem least_time {x y : ℕ} (p : Seed x y) {τ : ℝ} (ht : 0 < τ)
    (h : ‖walk (N (Q x) (R x) (S y) 12) τ b a‖ = 1) : time x y ≤ τ := by
  have hx := p.pos
  have hy := hx.trans_le p.le
  have hq := Qpos hx
  have hr := Rpos hx
  have hs := Spos hy
  obtain ⟨e,f⟩ := coefficients p
  have ne (k : ℕ) (hk : 0 < k) : freq k ≠ 0 :=
    div_ne_zero one_ne_zero (by exact_mod_cast hk.ne')
  have hu := forced hq hr hs e f (ne _ (by positivity)) h
  rw [add_comm] at e
  rw [mul_comm] at f
  have hw := forced hq hr hs e f (ne _ (by positivity)) h
  obtain ⟨m, hm, em⟩ := multiple_of_phase τ (by positivity) ht hu
  obtain ⟨n, _, en⟩ := multiple_of_phase τ (by positivity) ht hw
  have eq : (13*x)*m = (117*y)*n := by
    exact_mod_cast (mul_right_cancel₀ Real.pi_pos.ne' (em.symm.trans en))
  have hdiv : 9*y ∣ x*m := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 13)
    rw [← mul_assoc 13 x m, eq, show 13*(9*y) = 117*y by ring]
    exact dvd_mul_right _ _
  have le := Nat.le_of_dvd (show 0 < x*m by positivity)
    (p.coprime.mul_dvd_of_dvd_of_dvd (dvd_mul_right x m) hdiv)
  have hn : 117*x*y ≤ 13*x*m := by
    rw [show 117*x*y = 13*(x*(9*y)) by ring, mul_assoc]
    exact Nat.mul_le_mul_left _ le
  unfold time
  rw [em]
  apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
  exact_mod_cast hn

theorem first_transfer (n : ℕ) :
    IsLeast {τ : ℝ | 0 < τ ∧ ‖walk (normalized (family n)) τ b a‖ = 1} (tau n) := by
  exact ⟨⟨(positive n).2.2.2.2, amplitude (transfer (valid n))⟩,
    fun _ h => least_time (valid n) h.1 h.2⟩
end Branch
