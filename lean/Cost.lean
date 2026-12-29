import PowerTransfer

/-! Bound the order through the product of the odd exponents. -/
namespace Branch.Power
def digit (i : ℕ) := 2*(i+1)+1
def cost : List ℕ → ℕ
  | [] => 1
  | i::l => digit i * cost l

lemma step_size {o : Bool} {u v : Pair} (h : Fit o u v) (i : ℕ) :
    40*nn (raisePair (beta o v) i u) v ≤ (40*nn u v)^(digit i) := by
  have a : 4*(beta o v*u.t^2+1) ≤ (40*nn u v)^2 := by
    rw [← h.eqn.trans (add_comm _ _)]
    have b : alpha o v ≤ 369*v.t^2 := by
      cases o <;> simp [alpha]; omega
    calc
      _ ≤ 4*(369*v.t^2*u.t^2) := by gcongr; exact h.first.le
      _ ≤ _ := by unfold nn; ring_nf; omega
  rw [digit, pow_succ, pow_mul, mul_comm _ (40*nn u v)]
  change 40*(v.t*(u.t*(fac _ (i+1)).t)) ≤ _
  rw [← mul_assoc, ← mul_assoc, mul_assoc 40 v.t u.t]
  exact Nat.mul_le_mul_left _ ((fac_upper _ _).trans (Nat.pow_le_pow_left a _))

lemma magnitude (o : Bool) (l : List ℕ) :
    40*nn (play o l).1 (play o l).2 ≤ 40^cost l := by
  induction l generalizing o with
  | nil => exact le_rfl
  | cons i l ih =>
    have hf : Fit o (play (!o) l).2 (play (!o) l).1 := by
      simpa using (legal (!o) l).1.flip
    apply le_trans (step_size hf i)
    rw [cost,mul_comm (digit i),pow_mul]
    apply Nat.pow_le_pow_left
    unfold nn
    rw [mul_comm (play (!o) l).1.t]
    exact ih (!o)

abbrev vertices (l : List ℕ) := Node (play true l).1 (play true l).2

lemma coarse_card {u v : Pair} (h : Fit true u v) :
    Fintype.card (Node u v) ≤ (40*nn u v)^7 := by
  obtain ⟨hm,hx,_,h₁,h₂⟩ := h.bounds
  have hp := hm.trans_le (hx.trans h₁)
  have hr : R (xx u v) ≤ 312*(nn u v)^2 :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _))
  have hq : Q (xx u v) ≤ 39*(312*(nn u v)^2) :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hr)
  have hs : S (yy u v) ≤ 351*(nn u v)^2 :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _))
  rw [cardV]
  calc
    _ ≤ 3 + (39*(312*(nn u v)^2)) * (1 + 312*(nn u v)^2 * (1 + 351*(nn u v)^2 * (1+12))) := by
      gcongr
    _ ≤ _ := by
      have h2 : nn u v ^ 2 ≤ nn u v ^ 7 := Nat.pow_le_pow_right hp (by decide)
      have h4 : nn u v ^ 4 ≤ nn u v ^ 7 := Nat.pow_le_pow_right hp (by decide)
      have h6 : nn u v ^ 6 ≤ nn u v ^ 7 := Nat.pow_le_pow_right hp (by decide)
      have h7 : 0 < nn u v ^ 7 := by positivity
      ring_nf; omega

lemma card_bound (l : List ℕ) :
    Fintype.card (vertices l) ≤ (40^7)^cost l := by
  apply (coarse_card (legal true l).1).trans
  rw [← pow_mul, mul_comm 7, pow_mul]
  exact Nat.pow_le_pow_left (magnitude true l) 7

end Branch.Power
