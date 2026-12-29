import Pell

/-! An explicit sequence of pairwise nonisomorphic trees with perfect state transfer. -/
noncomputable section
namespace Branch
open Matrix V

def qAt (n : ℕ) := Q (seq n).1
def rAt (n : ℕ) := R (seq n).1
def sAt (n : ℕ) := S (seq n).2
def tau (n : ℕ) := time (seq n).1 (seq n).2

abbrev Vert (n : ℕ) := V (qAt n) (rAt n) (sAt n) 12
def family (n : ℕ) : SimpleGraph (Vert n) := tree _ _ _ _
instance (n : ℕ) : DecidableRel (family n).Adj := decTree

theorem positive (n : ℕ) :
    0 < qAt n ∧ 0 < rAt n ∧ 0 < sAt n ∧ 0 < (12:ℕ) ∧ 0 < tau n := by
  have p := valid n
  have hx := p.pos
  have hy := hx.trans_le p.le
  exact ⟨Qpos hx, Rpos hx, Spos hy, by decide, by unfold tau time; positivity⟩

theorem growth : StrictMono (fun n => Fintype.card (Vert n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hx := (valid n).pos
  have hy := hx.trans_le (valid n).le
  have ex : (seq n).1 < (seq (n+1)).1 := by rw [seq]; dsimp; omega
  have ey : (seq n).2 < (seq (n+1)).2 := by rw [seq]; dsimp; omega
  have ex2 := Nat.pow_lt_pow_left ex (by decide : 2 ≠ 0)
  have ey2 := Nat.pow_lt_pow_left ey (by decide : 2 ≠ 0)
  have hr : rAt n < rAt (n+1) := by unfold rAt R; omega
  have hq : qAt n < qAt (n+1) := by unfold qAt Q; unfold rAt at hr; omega
  have hs : sAt n < sAt (n+1) := by unfold sAt S; omega
  simp only [Vert, cardV]
  apply Nat.add_lt_add_left
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hq (by positivity))
  gcongr

theorem distinct : Pairwise fun m n => ¬ Nonempty (family m ≃g family n) := by
  intro m n h
  rintro ⟨iso⟩
  exact h (growth.injective iso.card_eq)

/-- All four branching factors are positive. The time is positive, and even the
entire evolved vector agrees exactly with the target. -/
theorem infinite_family :
    (Pairwise fun m n => ¬ Nonempty (family m ≃g family n)) ∧
    ∀ n : ℕ, 0 < qAt n ∧ 0 < rAt n ∧ 0 < sAt n ∧ 0 < (12:ℕ) ∧
      (family n).IsTree ∧ (V.a : Vert n) ≠ V.b ∧ 0 < tau n ∧
      walk (normalized (family n)) (tau n) *ᵥ basis a = basis b ∧
      ‖walk (normalized (family n)) (tau n) b a‖ = 1 := by
  refine ⟨distinct, fun n => ?_⟩
  obtain ⟨hq, hr, hs, ht, hτ⟩ := positive n
  have e := transfer (valid n)
  exact ⟨hq, hr, hs, ht, isTree, (by intro h; cases h), hτ, e, amplitude e⟩

end Branch
