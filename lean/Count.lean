import Cost
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A lower bound from any finite alphabet of odd exponents. -/
noncomputable section
namespace Branch.Power
open Finset

lemma digit_ge (i : ℕ) : 3 ≤ (digit i : ℝ) := by
  exact_mod_cast (show 3 ≤ digit i by unfold digit; omega)

def Large (η D L : ℝ) :=
  ∃ S : Finset (List ℕ), (L/D)^η ≤ (S.card:ℝ) ∧ ∀ l ∈ S, (cost l:ℝ) ≤ L

lemma base {η D L : ℝ} (hη : 0 ≤ η) (hL : 1 ≤ L) (h : L ≤ D) :
    Large η D L := by
  have hp : 0 < D := by linarith
  have h' : 0 < L := by linarith
  refine ⟨{[]},?_,by simpa [cost]⟩
  simp only [card_singleton, Nat.cast_one]
  exact Real.rpow_le_one (by positivity) ((div_le_one hp).mpr h) hη

lemma join_words {η D L : ℝ} {I : Finset ℕ} (hd : 0 < D) (hl : 0 < L)
    (hs : 1 ≤ ∑ i ∈ I, (digit i:ℝ)^(-η))
    (hh : ∀ i ∈ I, Large η D (L/digit i)) : Large η D L := by
  classical
  unfold Large at hh
  choose! S hS hw using hh
  let T (i : ℕ) := (S i).image (List.cons i)
  have dis : (I : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro w wi wj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp wi
    obtain ⟨b,_,e⟩ := Finset.mem_image.mp wj
    exact h (List.cons.inj e).1.symm
  refine ⟨I.biUnion T,?_,?_⟩
  · rw [Finset.card_biUnion dis, Nat.cast_sum]
    calc
      _ ≤ (L/D)^η * ∑ i ∈ I, (digit i:ℝ)^(-η) :=
        le_mul_of_one_le_right (by positivity) hs
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have hg : 0 < (digit i:ℝ) := by have := digit_ge i; linarith
        unfold T
        rw [Finset.card_image_of_injective _ (show Function.Injective (List.cons i) by
          intro a b e; exact (List.cons.inj e).2)]
        apply le_trans _ (hS i hi)
        rw [Real.rpow_neg hg.le, ← div_eq_mul_inv,
          ← Real.div_rpow (show 0 ≤ L/D by positivity) hg.le, div_right_comm]
  · intro l h
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    have hg : 0 < (digit i:ℝ) := by have := digit_ge i; linarith
    rw [cost, Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ hg).mp (hw i hi a ha)

theorem word_count {η D L : ℝ} {I : Finset ℕ} (hd : 1 ≤ D) (hη : 0 ≤ η)
    (bound : ∀ i ∈ I, (digit i:ℝ) ≤ D)
    (hs : 1 ≤ ∑ i ∈ I, (digit i:ℝ)^(-η)) (hL : 1 ≤ L) :
    Large η D L := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt L (by norm_num : (1:ℝ) < 3)
  induction n generalizing L with
  | zero => rw [pow_zero] at hn; linarith
  | succ n ih =>
    by_cases hl : L ≤ D
    · exact base hη hL hl
    apply join_words (I:=I) (by linarith) (by linarith) hs
    intro i hi
    have hg := digit_ge i
    have hp : 0 < (digit i:ℝ) := by linarith
    apply ih
    · exact (one_le_div hp).mpr ((bound i hi).trans (le_of_not_ge hl))
    · rw [div_lt_iff₀ hp]
      rw [pow_succ] at hn
      exact hn.trans_le (by gcongr)

end Branch.Power
