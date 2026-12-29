import Layered

/-! A transfer at a given positive time is equivalent to a single odd
integer simultaneously clearing the scalar roots to odd integers. -/
noncomputable section
namespace Branch.Depth
open Matrix

theorem phase_iff (τ : ℝ) (z : ℂ) :
    resonant τ z ↔ ∃ k : ℤ, (τ:ℂ)*z = (2*k+1)*(Real.pi:ℂ) := by
  unfold resonant
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro k
  constructor
  · intro e
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [e]
    ring
  · intro e
    rw [e]
    ring

def Test (h : ℕ) (b : ℕ → ℕ) (m : ℕ) : Prop :=
  Odd m ∧ ∀ z : ℂ, boundary h b z = 0 → ∃ k : ℤ, m*z = 2*k+1

theorem phase_pi (m : ℕ) (z : ℂ) :
    resonant (m*Real.pi) z ↔ ∃ k : ℤ, (m:ℂ)*z = 2*k+1 := by
  rw [phase_iff]
  push_cast
  apply exists_congr
  intro k
  rw [mul_right_comm, mul_left_inj' (show (Real.pi:ℂ) ≠ 0 by
    exact Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]

theorem Layers.arithmetic_iff {ι : Type} [DecidableEq ι] [Fintype ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {h : ℕ} {b : ℕ → ℕ} {a a' : ι}
    (T : Layers G h b a a') {τ : ℝ} (ht : 0 < τ) :
    ‖walk (normalized G) τ a' a‖ = 1 ↔ ∃ m : ℕ, τ = m * Real.pi ∧ Test h b m := by
  rw [T.transfer_iff]
  constructor
  · intro H
    have h1 := H 1 ((mode_iff T.pos T.param _).mp (one_mode h b))
    obtain ⟨m,_,hm⟩ := multiple_of_phase τ (n := 1) (by decide) ht (by simpa [freq] using h1)
    simp only [Nat.cast_one, one_mul] at hm
    rw [hm] at h1 H
    obtain ⟨k,he⟩ := (phase_pi m _).mp h1
    rw [mul_one] at he
    have ek : (m:ℤ) = 2*k+1 := by exact_mod_cast he
    refine ⟨m,hm,⟨k.toNat,by omega⟩,fun z hz => (phase_pi _ _).mp (H z hz)⟩
  · rintro ⟨m,rfl,_,hm⟩ z hz
    exact (phase_pi _ _).mpr (hm z hz)
end Branch.Depth
