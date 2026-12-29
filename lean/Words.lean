import OddPower

/-! Decode the alternating choices using the smaller solution to each equation. -/
namespace Branch.Power
def alpha (o : Bool) (v : Pair) :=
  if o then 288*v.t^2 - 8*v.s^2 else 369*v.t^2 - 8*v.s^2

def beta (o : Bool) (v : Pair) :=
  if o then 648*v.t^2 - 369*v.s^2 else 648*v.t^2 - 288*v.s^2

structure Fit (o : Bool) (u v : Pair) : Prop where
  first : u.OK
  second : v.OK
  eqn : alpha o v * u.s^2 = 1 + beta o v * u.t^2

variable {o : Bool} {u v : Pair}
lemma margins (o : Bool) (hv : v.OK) : v.t^2 < alpha o v ∧ v.t^2 < beta o v := by
  have h := Nat.pow_le_pow_left hv.le 2
  have ht := hv.big
  have h' : 0 < v.t^2 := by positivity
  cases o <;> simp [alpha,beta] <;> omega

def relation (u v : Pair) :=
  288*v.t^2*u.s^2 + 369*v.s^2*u.t^2 =
  1 + 648*v.t^2*u.t^2 + 8*v.s^2*u.s^2

lemma clear_side (_hv : v.OK) (n : ℕ) :
    alpha o v * n = (if o then 288 else 369)*v.t^2*n - 8*v.s^2*n ∧
    beta o v * n = 648*v.t^2*n - (if o then 369 else 288)*v.s^2*n := by
  cases o <;> simp [alpha,beta,Nat.sub_mul]

lemma fit_iff (o : Bool) (hu : u.OK) (hv : v.OK) :
    Fit o u v ↔ if o then relation u v else relation v u := by
  have h := Nat.pow_le_pow_left hv.le 2
  have e : 8*v.s^2*u.s^2 ≤ (if o then 288 else 369)*v.t^2*u.s^2 := by
    apply Nat.mul_le_mul_right
    cases o <;> simp <;> omega
  have f : (if o then 369 else 288)*v.s^2*u.t^2 ≤ 648*v.t^2*u.t^2 := by
    apply Nat.mul_le_mul_right
    cases o <;> simp <;> omega
  rw [show Fit o u v ↔ alpha o v * u.s^2 = 1 + beta o v * u.t^2 from
        ⟨Fit.eqn,fun he => ⟨hu,hv,he⟩⟩, (clear_side (o:=o) hv _).1, (clear_side (o:=o) hv _).2]
  cases o <;> simp only [Bool.false_eq_true, if_false, if_true, relation] at *
  all_goals
    ring_nf at e f ⊢
    omega

lemma Fit.flip (h : Fit o u v) : Fit (!o) v u := by
  rw [fit_iff _ h.second h.first]
  have he := (fit_iff o h.first h.second).mp h
  cases o <;> exact he

lemma Fit.up (h : Fit o u v) (j : ℕ) :
    Fit o (raisePair (beta o v) j u) v :=
  ⟨raise_ok _ _ h.first,h.second,raise_eq h.eqn j⟩

def start : Pair := ⟨1,1⟩

lemma start_ok : start.OK := ⟨by decide,by decide,⟨0,rfl⟩,⟨0,rfl⟩⟩

def play (o : Bool) : List ℕ → Pair × Pair
  | [] => (start,start)
  | i::l =>
    let r := play (!o) l
    (raisePair (beta o r.1) i r.2, r.1)

lemma legal (o : Bool) (l : List ℕ) :
    Fit o (play o l).1 (play o l).2 ∧ (play o l).2.t ≤ (play o l).1.t := by
  induction l generalizing o with
  | nil =>
    exact ⟨⟨start_ok,start_ok,by cases o <;> decide⟩,le_rfl⟩
  | cons i l ih =>
    have he : Fit o (play (!o) l).2 (play (!o) l).1 := by
      simpa using (ih (!o)).1.flip
    exact ⟨he.up i,(raise_gt (margins o he.second).2 he.first i).le.trans
      (he.up i).first.le⟩

lemma play_big (o : Bool) (i : ℕ) (l : List ℕ) :
    (play o (i::l)).2.t < (play o (i::l)).1.t := by
  have hh := (legal (!o) l).1
  exact (raise_gt (margins o hh.first).2 hh.second i).trans_le
    (legal o (i::l)).1.first.le

private lemma decode {i j : ℕ} {r s : Pair × Pair}
    (hr : Fit (!o) r.1 r.2) (hs : Fit (!o) s.1 s.2)
    (br : r.2.t ≤ r.1.t) (bs : s.2.t ≤ s.1.t)
    (e : (raisePair (beta o r.1) i r.2, r.1) =
      (raisePair (beta o s.1) j s.2, s.1)) : i = j ∧ r = s := by
  rcases r with ⟨v,u⟩
  rcases s with ⟨v',u'⟩
  simp only [Prod.mk.injEq] at *
  obtain ⟨eq,rfl⟩ := e
  have h : Fit o u v := by simpa using hr.flip
  have h' : Fit o u' v := by simpa using hs.flip
  have ma := margins o h.second
  have eu := small_unique ma.1 br bs h.eqn h'.eqn
  subst u'
  exact ⟨raise_inj (lt_of_le_of_lt (Nat.zero_le _) ma.2) h.first eq,rfl,rfl⟩

theorem play_injective (o : Bool) : Function.Injective (play o) := by
  intro l k
  induction l generalizing o k with
  | nil =>
    cases k with
    | nil => intro; rfl
    | cons j k =>
      intro e
      have h := play_big o j k
      rw [← e] at h
      exact (lt_irrefl _ h).elim
  | cons i l ih =>
    cases k with
    | nil =>
      intro e
      have h := play_big o i l
      rw [e] at h
      exact (lt_irrefl _ h).elim
    | cons j k =>
      intro e
      obtain ⟨e₁,e₂⟩ := decode (o:=o) (i:=i) (j:=j)
        (legal (!o) l).1 (legal (!o) k).1 (legal (!o) l).2 (legal (!o) k).2 e
      rw [e₁, ih (!o) e₂]

end Branch.Power
