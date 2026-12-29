import Certificate
import Mathlib.Tactic.NormNum

/-! The integer parametrization and the transfer time. -/
noncomputable section
namespace Branch
open Matrix V

structure Seed (x y : ℕ) : Prop where
  pos : 0 < x
  le : x ≤ y
  oddX : Odd x
  oddY : Odd y
  eqn : 280*x^2 = 279*y^2 + 1

def seq : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n+1 =>
    let p := seq n
    (559*p.1 + 558*p.2, 560*p.1 + 559*p.2)

lemma Seed.next {x y : ℕ} (p : Seed x y) :
    Seed (559*x + 558*y) (560*x + 559*y) := by
  obtain ⟨hx, _, ⟨a, ha⟩, ⟨b, hb⟩, e⟩ := p
  refine ⟨by omega, by omega, ⟨559*a+558*b+558, by omega⟩,
    ⟨560*a+559*b+559, by omega⟩, ?_⟩
  calc
    _ = 279*(560*x+559*y)^2 - 279*y^2 + 280*x^2 := by
      have h : 279*y^2 ≤ 279*(560*x+559*y)^2 := by
        gcongr
        omega
      apply Nat.add_right_cancel (m := 279*y^2)
      rw [add_right_comm (_ - _), Nat.sub_add_cancel h]
      ring
    _ = _ := by
      have h : 279*y^2 ≤ 279*(560*x+559*y)^2 := by
        gcongr
        omega
      omega

theorem valid (n : ℕ) : Seed (seq n).1 (seq n).2 := by
  induction n with
  | zero => exact ⟨by decide, by decide, ⟨0,rfl⟩, ⟨0,rfl⟩, by decide⟩
  | succ n ih => exact ih.next

def R (x : ℕ) := 312*x^2 - 1
def Q (x : ℕ) := 39*R x - 2
def S (y : ℕ) := 351*y^2 - 1
def time (x y : ℕ) := ((117:ℝ)*x*y)*Real.pi
def freq (n : ℕ) : ℂ := 1 / (n:ℂ)

variable {x y : ℕ}

lemma Rpos (hx : 0 < x) : 0 < R x := by
  have : 0 < x^2 := by positivity
  unfold R
  omega

lemma Qpos (hx : 0 < x) : 0 < Q x := by
  have := Rpos hx
  unfold Q
  omega

lemma Spos (hy : 0 < y) : 0 < S y := by
  have : 0 < y^2 := by positivity
  unfold S
  omega

lemma castR (hx : 0 < x) : (R x : ℂ) + 1 = 312*(x:ℂ)^2 := by
  have : 0 < x^2 := by positivity
  exact_mod_cast (show R x + 1 = 312*x^2 by unfold R; omega)

lemma castS (hy : 0 < y) : (S y : ℂ) + 1 = 351*(y:ℂ)^2 := by
  have : 0 < y^2 := by positivity
  exact_mod_cast (show S y + 1 = 351*y^2 by unfold S; omega)

lemma castQ (hx : 0 < x) : (Q x : ℂ) + 2 = 39*(R x:ℂ) := by
  have := Rpos hx
  exact_mod_cast (show Q x + 2 = 39*R x by unfold Q; omega)

lemma leftTerm (hx : 0 < x) :
    A (Q x) * (1 - B (R x)) = 1/(6084*(x:ℂ)^2) := by
  have hr : (R x : ℂ) ≠ 0 := by exact_mod_cast (Rpos hx).ne'
  unfold A B
  rw [castQ hx, show (6084:ℂ)*x^2 = 39*((R x:ℂ)+1)/2 by rw [castR hx]; ring]
  field_simp [ne_add1]
  ring

lemma coefficients (p : Seed x y) :
    freq (13*x)^2 + freq (117*y)^2 =
      traceTerm (A (Q x)) (B (R x)) (B (S y)) (B 12) ∧
    freq (13*x)^2 * freq (117*y)^2 =
      detTerm (A (Q x)) (B (R x)) (B (S y)) (B 12) := by
  have hx := p.pos
  have hy := hx.trans_le p.le
  have nx : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have ny : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have e : 280*(x:ℂ)^2 = 279*(y:ℂ)^2 + 1 := by exact_mod_cast p.eqn
  unfold traceTerm detTerm
  rw [leftTerm hx]
  unfold B freq
  rw [castR hx, castS hy]
  push_cast
  constructor
  · field_simp
    ring_nf
    field_simp
    ring_nf
    linear_combination -(2313441 * (y:ℂ)^4 * (x:ℂ)^4) * e
  · field_simp
    ring_nf
    field_simp

lemma phase {τ : ℝ} {n : ℕ} (h : Odd n) {d : ℂ}
    (eq : (τ : ℂ)*d = (n:ℂ)*Real.pi) : resonant τ d := by
  unfold resonant
  rw [eq, mul_assoc, Complex.exp_nat_mul, Complex.exp_pi_mul_I, h.neg_one_pow]

lemma phases (p : Seed x y) : resonant (time x y) 1 ∧
    resonant (time x y) (freq (13*x)) ∧ resonant (time x y) (freq (117*y)) := by
  have nx : (x:ℂ) ≠ 0 := by exact_mod_cast p.pos.ne'
  have ny : (y:ℂ) ≠ 0 := by exact_mod_cast (p.pos.trans_le p.le).ne'
  refine ⟨phase (((show Odd 117 from ⟨58,rfl⟩).mul p.oddX).mul p.oddY) ?_,
    phase ((show Odd 9 from ⟨4,rfl⟩).mul p.oddY) ?_, phase p.oddX ?_⟩
  all_goals simp only [time, freq]; push_cast; field_simp <;> ring

lemma freq_lt_ne {m n : ℕ} (h : m < n) : freq m ^ 2 ≠ freq n ^ 2 := by
  have h' : m^2 ≠ n^2 := (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).ne
  simp only [freq, one_div, inv_pow, ne_eq, _root_.inv_inj]
  exact_mod_cast h'

theorem transfer (p : Seed x y) :
    walk (N (Q x) (R x) (S y) 12) (time x y) *ᵥ basis a = basis b := by
  obtain ⟨ht, hu, hw⟩ := phases p
  obtain ⟨hs,hp⟩ := coefficients p
  have hx := p.pos
  have hl := p.le
  have f : freq 1 = 1 := by simp [freq]
  apply certificate _ _ _ ht hu hw _ _ _ hs hp
  · rw [← f]; exact freq_lt_ne (by omega)
  · rw [← f]; exact freq_lt_ne (by omega)
  · exact freq_lt_ne (by omega)
end Branch
