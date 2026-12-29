import Support
/-! A scalar shooting test for the quotient at every positive depth. -/
noncomputable section
namespace Branch
namespace Depth

variable {h : ℕ} {b : ℕ → ℕ}

def Positive (h : ℕ) (b : ℕ → ℕ) := ∀ i, 1 ≤ i → i ≤ h → 0 < b i

def up (i : ℕ) := if i = 0 then 0 else if i = 1 then 2 else 1

def down (h : ℕ) (b : ℕ → ℕ) (i : ℕ) := if i = 0 then 1 else if i ≤ h then b i else 0

abbrev Cells (h : ℕ) := Fin (h+2)

def idx (h j : ℕ) : Cells h := ⟨min j (h+1), by omega⟩

@[simp] lemma idx_val {j : ℕ} (hj : j ≤ h+1) : (idx h j).val = j := min_eq_left hj

@[simp] lemma idx_self (i : Cells h) : idx h i.val = i := by
  apply Fin.ext
  exact idx_val (by omega)

def quotient (h : ℕ) (b : ℕ → ℕ) : (Cells h → ℂ) →ₗ[ℂ] (Cells h → ℂ) where
  toFun f i := ((up i.val : ℂ) * f (idx h (i.val-1)) +
    (down h b i.val : ℂ) * f (idx h (i.val+1))) /
      ((up i.val : ℂ) + (down h b i.val : ℂ))
  map_add' f g := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext i; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma quotient_at (b : ℕ → ℕ) (f : Cells h → ℂ) {j : ℕ} (hj : j ≤ h+1) :
    quotient h b f (idx h j) = ((up j : ℂ)*f (idx h (j-1)) +
    (down h b j : ℂ)*f (idx h (j+1))) / ((up j : ℂ)+(down h b j : ℂ)) := by
  simp [quotient, idx_val hj]

lemma up_pos {j : ℕ} (hj : 0 < j) : 0 < up j := by
  unfold up
  split_ifs <;> omega

lemma denom_pos (h : ℕ) (b : ℕ → ℕ) (j : ℕ) :
    0 < up j + down h b j := by
  by_cases e : j = 0
  · simp [e, up, down]
  · have := up_pos (Nat.pos_of_ne_zero e)
    omega

lemma denom_ne (h : ℕ) (b : ℕ → ℕ) (j : ℕ) :
    (up j : ℂ)+(down h b j : ℂ) ≠ 0 := by exact_mod_cast (denom_pos h b j).ne'

lemma one_mode (h : ℕ) (b : ℕ → ℕ) : Mode (quotient h b) 1 := by
  refine ⟨fun _ => 1, fun e => ?_, ?_⟩
  · have := congrFun e (idx h 0)
    exact one_ne_zero this
  · funext i
    simp [quotient, div_self (denom_ne h b i.val)]

def shot (b : ℕ → ℕ) (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => z
  | n+2 => (((up (n+1):ℂ)+b (n+1))*z*shot b z (n+1) -
      (up (n+1):ℂ)*shot b z n) / b (n+1)

def boundary (h : ℕ) (b : ℕ → ℕ) (z : ℂ) := z * shot b z (h+1) - shot b z h

lemma propagate (hb : Positive h b) {z : ℂ} {f : Cells h → ℂ}
    (hf : quotient h b f = z • f) (j : ℕ) (hj : j ≤ h+1) :
    f (idx h j) = shot b z j * f (idx h 0) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [shot]
  | one =>
    have e := congrFun hf (idx h 0)
    rw [quotient_at _ _ (by omega)] at e
    simpa [up, down, shot] using e
  | more n ih ih' =>
    have e := congrFun hf (idx h (n+1))
    rw [quotient_at _ _ (by omega), div_eq_iff (denom_ne _ _ _)] at e
    have hd : down h b (n+1) = b (n+1) := by simp [down, show n+1 ≤ h by omega]
    rw [hd, Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, ih (by omega), ih' (by omega)] at e
    have hn : (b (n+1) : ℂ) ≠ 0 := by exact_mod_cast (hb _ (by omega) (by omega)).ne'
    rw [shot]
    field_simp
    linear_combination e

lemma first_ne (hb : Positive h b) {z : ℂ} {f : Cells h → ℂ}
    (hf : quotient h b f = z • f) (hne : f ≠ 0) : f (idx h 0) ≠ 0 := by
  intro he
  apply hne
  funext i
  have := propagate hb hf i.val (by omega)
  simpa [he] using this

theorem mode_iff (hh : 0 < h) (hb : Positive h b) (z : ℂ) :
    Mode (quotient h b) z ↔ boundary h b z = 0 := by
  have hl : up (h+1) = 1 := by simp [up, hh.ne']
  have hd : down h b (h+1) = 0 := by simp [down]
  constructor
  · rintro ⟨f,hn,hf⟩
    have e := congrFun hf (idx h (h+1))
    rw [quotient_at _ _ le_rfl, hl, hd, Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul,
      propagate hb hf h (by omega), propagate hb hf _ le_rfl] at e
    apply mul_right_cancel₀ (first_ne hb hf hn)
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero, div_one] at e
    unfold boundary
    linear_combination -e
  · intro he
    let f : Cells h → ℂ := fun i => shot b z i.val
    have ev (j : ℕ) (hj : j ≤ h+1) : f (idx h j) = shot b z j := by simp [f,idx_val hj]
    refine ⟨f, ?_, ?_⟩
    · intro e
      have := congrFun e (idx h 0)
      rw [ev _ (by omega), shot] at this
      exact one_ne_zero this
    · funext i
      obtain ⟨j,hj,rfl⟩ : ∃ j, j ≤ h+1 ∧ i = idx h j := ⟨i.val,by omega,(idx_self _).symm⟩
      rw [quotient_at _ _ hj, Pi.smul_apply, smul_eq_mul, ev _ hj]
      by_cases e : j = h+1
      · subst j
        rw [hl, hd, Nat.add_sub_cancel, ev _ (by omega)]
        simpa using (sub_eq_zero.mp he).symm
      cases j with
      | zero =>
        rw [ev (0+1) (by omega)]
        simp [shot, up, down]
      | succ n =>
        have hd' : down h b (n+1) = b (n+1) := by simp [down, show n+1 ≤ h by omega]
        rw [div_eq_iff (denom_ne _ _ _), hd', Nat.add_sub_cancel, ev _ (by omega),
          ev _ (by omega), shot.eq_3]
        have hn : (b (n+1) : ℂ) ≠ 0 := by exact_mod_cast (hb _ (by omega) (by omega)).ne'
        field_simp
        ring

lemma odd_zero (b : ℕ → ℕ) (k : ℕ) : shot b 0 (2*k+1) = 0 := by
  induction k with
  | zero => simp [shot]
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega, shot, ih]
    simp

end Depth
end Branch
