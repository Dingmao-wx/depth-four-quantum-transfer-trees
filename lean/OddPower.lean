import Minimum
import Mathlib.Tactic.Linarith

/-! Odd powers of solutions of a binary quadratic equation. -/
namespace Branch.Power

structure Pair where
  s : ℕ
  t : ℕ
deriving DecidableEq

structure Pair.OK (u : Pair) : Prop where
  pos : 0 < u.s
  le : u.s ≤ u.t
  os : Odd u.s
  ot : Odd u.t

lemma Pair.OK.big {u : Pair} (h : u.OK) : 0 < u.t := h.pos.trans_le h.le

def fac (p : ℕ) : ℕ → Pair
  | 0 => ⟨1,1⟩
  | j+1 =>
    let u := fac p j
    ⟨(2*p+1)*u.s+2*p*u.t, (2*p+2)*u.s+(2*p+1)*u.t⟩

variable {p a b j H : ℕ} {u v : Pair}

lemma fac_eq (p j : ℕ) :
    (p+1)*(fac p j).s^2 = 1+p*(fac p j).t^2 := by
  induction j with
  | zero => simp [fac, add_comm]
  | succ j ih =>
    rw [fac]
    dsimp
    apply Nat.add_right_cancel (m := p*(fac p j).t^2)
    calc
      _ = (p+1)*(fac p j).s^2 +
        p*((2*p+2)*(fac p j).s+(2*p+1)*(fac p j).t)^2 := by ring
      _ = _ := by rw [ih]; ring

lemma fac_ok (p j : ℕ) : (fac p j).OK := by
  induction j with
  | zero => exact ⟨by simp [fac],by simp [fac],⟨0,rfl⟩,⟨0,rfl⟩⟩
  | succ j ih =>
    obtain ⟨hp,_,⟨x,hx⟩,⟨y,hy⟩⟩ := ih
    rw [fac]
    constructor <;> dsimp
    · positivity
    · gcongr <;> omega
    · refine ⟨p*(fac p j).s+x+p*(fac p j).t, ?_⟩
      rw [hx]; ring
    · refine ⟨(p+1)*(fac p j).s+p*(fac p j).t+y, ?_⟩
      rw [hy]; ring

lemma fac_mono (hp : 0 < p) : StrictMono (fun i => (fac p i).s) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have ho := (fac_ok p i).big
  rw [fac]
  dsimp
  have h := Nat.le_mul_of_pos_left (fac p i).s (by omega : 0 < 2*p+1)
  exact lt_of_le_of_lt h (Nat.lt_add_of_pos_right (by positivity))

lemma fac_upper (p j : ℕ) : (fac p j).t ≤ (4*(p+1))^j := by
  induction j with
  | zero => simp [fac]
  | succ j ih =>
    rw [fac, pow_succ]
    dsimp
    have h := (fac_ok p j).le.trans ih
    calc
      _ ≤ (2*p+2)*(4*(p+1))^j+(2*p+1)*(4*(p+1))^j := by gcongr
      _ ≤ _ := by rw [← add_mul, mul_comm _ (4*(p+1))]; gcongr; omega

def raisePair (b j : ℕ) (u : Pair) : Pair :=
  let r := fac (b*u.t^2) (j+1)
  ⟨u.s*r.s,u.t*r.t⟩

lemma raise_ok (b j : ℕ) (hu : u.OK) : (raisePair b j u).OK := by
  have h := fac_ok (b*u.t^2) (j+1)
  exact ⟨Nat.mul_pos hu.pos h.pos, Nat.mul_le_mul hu.le h.le,
    hu.os.mul h.os, hu.ot.mul h.ot⟩

lemma raise_eq (he : a*u.s^2 = 1+b*u.t^2) (j : ℕ) :
    a*(raisePair b j u).s^2 = 1+b*(raisePair b j u).t^2 := by
  simp only [raisePair, mul_pow u.s, mul_pow u.t, ← mul_assoc, he]
  rw [add_comm 1 (b*u.t^2)]
  exact fac_eq _ _

lemma raise_gt (hb : H^2 < b) (hu : u.OK) (j : ℕ) :
    H < (raisePair b j u).s := by
  have ht := hu.big
  have e : b ≤ b*u.t^2 := Nat.le_mul_of_pos_right b (by positivity)
  have hs : H ≤ H^2 := by nlinarith
  have hp : 0 < b*u.t^2 := by omega
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ hu.pos)
  apply lt_of_lt_of_le _ ((fac_mono hp).monotone (Nat.succ_le_succ (Nat.zero_le j)))
  simp [fac]; omega

lemma raise_inj (hb : 0 < b) (hu : u.OK) : Function.Injective (fun j => raisePair b j u) := by
  have ht := hu.big
  intro i j e
  have h := congrArg Pair.s e
  change u.s*(fac (b*u.t^2) (i+1)).s = u.s*(fac (b*u.t^2) (j+1)).s at h
  exact Nat.succ.inj ((fac_mono (p := b*u.t^2) (by positivity)).injective
    (Nat.eq_of_mul_eq_mul_left hu.pos h))

lemma small_unique (ha : H^2 < a) (hu : u.t ≤ H) (hv : v.t ≤ H)
    (eu : a*u.s^2 = 1+b*u.t^2) (ev : a*v.s^2 = 1+b*v.t^2) : u = v := by
  have hu' := (Nat.pow_le_pow_left hu 2).trans_lt ha
  have hv' := (Nat.pow_le_pow_left hv 2).trans_lt ha
  have e : a*(u.s^2*v.t^2)+u.t^2 = a*(v.s^2*u.t^2)+v.t^2 := by
    rw [← mul_assoc, ← mul_assoc a, eu, ev]
    ring
  have he := congrArg (fun x => x % a) e
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hu', Nat.mod_eq_of_lt hv'] at he
  have ht : u.t = v.t := by nlinarith
  have hs : u.s = v.s := by
    rw [ht] at eu
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) (eu.trans ev.symm)
    nlinarith
  cases u; cases v; congr
end Branch.Power

