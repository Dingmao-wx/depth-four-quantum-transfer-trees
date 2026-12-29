import Coordinates
/-! Perfect transfer and its least time throughout the alternating family. -/
noncomputable section
namespace Branch.Power
open Matrix V

private lemma coeff {x y m n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hm : 0 < m) (hn : 0 < n)
    (hp : x*y = m*n)
    (he : 288*x^2 + 369*y^2 = 1 + 648*n^2 + 8*m^2) :
    freq (13*m)^2 + freq (117*n)^2 =
      traceTerm (A (Q x)) (B (R x)) (B (S y)) (B 12) ∧
    freq (13*m)^2 * freq (117*n)^2 =
      detTerm (A (Q x)) (B (R x)) (B (S y)) (B 12) := by
  have nx : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have ny : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have nm : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : 288*(x:ℂ)^2 + 369*(y:ℂ)^2 = 1 + 648*(n:ℂ)^2 + 8*(m:ℂ)^2 :=
    by exact_mod_cast he
  have f : (x:ℂ)*y = (m:ℂ)*n := by exact_mod_cast hp
  have dn : ((m:ℂ)*n)^2 ≠ 0 := pow_ne_zero _ (mul_ne_zero nm nn)
  unfold traceTerm detTerm
  rw [leftTerm hx]
  unfold B freq
  rw [castR hx, castS hy]
  push_cast
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (109512:ℂ) ≠ 0) dn)
    calc
      _ = 648*(n:ℂ)^2 + 8*m^2 := by field_simp; ring
      _ = 288*(x:ℂ)^2 + 369*y^2 - 1 := by linear_combination -e
      _ = _ := by rw [← f]; field_simp; ring_nf; field_simp; ring
  · apply mul_left_cancel₀ dn
    calc
      _ = (1:ℂ)/(13^2*117^2) := by field_simp; ring
      _ = _ := by rw [← f]; field_simp; ring_nf; field_simp

def tick (u v : Pair) := Nat.lcm (13*mm u v) (117*nn u v)
def first (u v : Pair) : ℝ := tick u v * Real.pi

private lemma odd_phase {L r : ℕ} (ho : Odd L) (hr : 0 < r) (hd : r ∣ L) :
    resonant (L * Real.pi) (freq r) := by
  obtain ⟨k,e⟩ := hd
  have hk := ho.of_dvd_nat (show k ∣ L by rw [e]; exact dvd_mul_left k r)
  apply phase hk
  have nr : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold freq
  rw [e]
  push_cast
  field_simp
  ring

variable {u v : Pair}
lemma least (h : Fit true u v) :
    IsLeast {τ : ℝ | 0 < τ ∧ ‖walk (normalized (graph u v)) τ b a‖ = 1} (first u v) := by
  obtain ⟨hm,hx,hy,ex,_⟩ := h.bounds
  have hn := hm.trans_le (hx.trans ex)
  have mp : 0 < 13*mm u v := by positivity
  have np : 0 < 117*nn u v := by positivity
  obtain ⟨es,ep⟩ := coeff (hm.trans_le hx) (hm.trans_le hy) hm hn (products u v) h.quad
  have ht : 0 < tick u v := Nat.lcm_pos mp np
  have od : Odd (tick u v) :=
    (((show Odd 13 from ⟨6,rfl⟩).mul (h.second.os.mul h.first.os)).mul
      ((show Odd 117 from ⟨58,rfl⟩).mul (h.second.ot.mul h.first.ot))).of_dvd_nat
        (Nat.lcm_dvd_mul _ _)
  constructor
  · refine ⟨by unfold first; positivity, amplitude ?_⟩
    have hu := odd_phase od mp (Nat.dvd_lcm_left _ _)
    have hv := odd_phase od np (Nat.dvd_lcm_right _ _)
    have hw : resonant (first u v) 1 := by
      apply phase od
      simp [first]
    apply certificate _ _ _ hw hu hv _ _ _ es ep
    · rw [← show freq 1 = 1 by simp [freq]]
      exact freq_lt_ne (by omega)
    · rw [← show freq 1 = 1 by simp [freq]]
      exact freq_lt_ne (by omega)
    · exact freq_lt_ne (by omega)
  · rintro τ ⟨htau,amp⟩
    have hq := Qpos (hm.trans_le hx)
    have hr := Rpos (hm.trans_le hx)
    have hs := Spos (hm.trans_le hy)
    have ne (k : ℕ) (hk : 0 < k) : freq k ≠ 0 :=
      div_ne_zero one_ne_zero (by exact_mod_cast hk.ne')
    obtain ⟨i,hi,ei⟩ := multiple_of_phase τ mp htau (forced hq hr hs es ep (ne _ mp) amp)
    rw [add_comm] at es
    rw [mul_comm] at ep
    obtain ⟨j,_,ej⟩ := multiple_of_phase τ np htau (forced hq hr hs es ep (ne _ np) amp)
    have e : 13*mm u v*i = 117*nn u v*j :=
      by exact_mod_cast (mul_right_cancel₀ Real.pi_pos.ne' (ei.symm.trans ej))
    have le : tick u v ≤ 13*mm u v*i := Nat.le_of_dvd (by positivity)
      (Nat.lcm_dvd (dvd_mul_right _ _) (by rw [e]; exact dvd_mul_right _ _))
    unfold first
    rw [ei]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) Real.pi_pos.le

abbrev trees (l : List ℕ) := graph (play true l).1 (play true l).2
def leastTime (l : List ℕ) := first (play true l).1 (play true l).2

set_option maxHeartbeats 800000 in
theorem alternating :
    (Pairwise fun l k => ¬ Nonempty (trees l ≃g trees k)) ∧
    ∀ l : List ℕ, (trees l).IsTree ∧
      IsLeast {τ : ℝ | 0 < τ ∧ ‖walk (normalized (trees l)) τ b a‖ = 1} (leastTime l) := by
  constructor
  case right =>
    intro l
    exact ⟨isTree, least (legal true l).1⟩
  intro l k h
  rintro ⟨iso⟩
  exact h (play_injective true (iso_recover (legal true l).1 (legal true k).1 iso))

end Branch.Power
