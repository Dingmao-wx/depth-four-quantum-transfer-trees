import Count

/-! An explicit superlogarithmic counting statement for actual trees. -/
noncomputable section
namespace Branch.Power
open Filter Topology Finset

lemma exponent : ∃ η : ℝ, 1 < η ∧ 1 ≤ ∑ i ∈ range 7, (digit i:ℝ)^(-η) := by
  let f (r : ℝ) := ∑ i ∈ range 7, (digit i:ℝ)^(-r)
  have e : 1 < f 1 := by
    norm_num [f, Finset.sum_range_succ, digit, Real.rpow_neg]
  have h : Continuous f := by
    apply continuous_finset_sum
    intro i _
    have hp : 0 < (digit i:ℝ) := by have := digit_ge i; linarith
    exact continuous_const.rpow (continuous_id.neg) (fun _ => Or.inl hp.ne')
  have h' : ∀ᶠ x : ℝ in 𝓝[>] (1:ℝ), 1 < f x :=
    (h.continuousAt.eventually (lt_mem_nhds e)).filter_mono nhdsWithin_le_nhds
  obtain ⟨η,hη,hf⟩ := (eventually_mem_nhdsWithin.and h').exists
  exact ⟨η, hη, hf.le⟩

def radix : ℝ := 40^7

theorem many {η D M : ℝ} {I : Finset ℕ} (hd : 1 ≤ D) (hη : 0 ≤ η)
    (bound : ∀ i ∈ I, (digit i:ℝ) ≤ D)
    (hs : 1 ≤ ∑ i ∈ I, (digit i:ℝ)^(-η)) (hM : radix ≤ M) :
    ∃ S : Finset (List ℕ),
      (Real.log M / (Real.log radix * D))^η ≤ (S.card:ℝ) ∧
      ∀ l ∈ S, (Fintype.card (vertices l):ℝ) ≤ M := by
  have hr : 1 < radix := by unfold radix; norm_num
  have hp : 0 < radix := by linarith
  have hm : 0 < M := by linarith
  have hl := Real.log_pos hr
  have hx : 1 ≤ Real.log M / Real.log radix :=
    (one_le_div hl).mpr (Real.log_le_log hp hM)
  obtain ⟨S,hh,he⟩ := word_count hd hη bound hs hx
  refine ⟨S, by rwa [← div_div], ?_⟩
  intro l h
  have hlog := (le_div_iff₀ hl).mp (he l h)
  have hc : (Fintype.card (vertices l):ℝ) ≤ radix^cost l := by
    unfold radix
    exact_mod_cast card_bound l
  apply hc.trans
  rw [← Real.log_le_log_iff (by positivity) hm, Real.log_pow]
  exact hlog

theorem superlog :
    ∃ η : ℝ, 1 < η ∧ ∀ M : ℝ, radix ≤ M →
      ∃ S : Finset (List ℕ),
        (Real.log M / (Real.log radix * 15))^η ≤ (S.card:ℝ) ∧
        (∀ l ∈ S, (Fintype.card (vertices l):ℝ) ≤ M) ∧
        (Set.Pairwise (S : Set (List ℕ)) fun l k => ¬ Nonempty (trees l ≃g trees k)) ∧
        ∀ l ∈ S, (trees l).IsTree ∧
          IsLeast {τ : ℝ | 0 < τ ∧ ‖walk (normalized (trees l)) τ V.b V.a‖ = 1}
            (leastTime l) := by
  obtain ⟨η,hη,hs⟩ := exponent
  refine ⟨η,hη,fun M hM => ?_⟩
  have b : ∀ i ∈ range 7, (digit i:ℝ) ≤ 15 := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact_mod_cast (show digit i ≤ 15 by unfold digit; omega)
  obtain ⟨S,hc,hv⟩ := many (by norm_num) (by linarith : 0 ≤ η) b hs hM
  exact ⟨S,hc,hv,fun _ _ _ _ h => alternating.1 h,fun l _ => alternating.2 l⟩

end Branch.Power
