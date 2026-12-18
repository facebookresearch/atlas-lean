/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-!
# Compare likelihood schedules from their terminal event envelopes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169.
-/

@[expose] public section

namespace MathlibExt.Probability.EventBudgetSchedule
open Finset

/-- **Reachable probabilities of a binary event after a sequence of likelihood caps.**
In one step both the event probability and its complement can change by factors of at
most the supplied cap in either direction. The starting and intermediate values are
probabilities. An empty schedule leaves the event unchanged. The steps are chronological.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan uses events to compare finite laws. This sequence of
probability-change constraints is defined here. -/
def reachable : List ℝ → ℝ → ℝ → Prop
  | [], x, y => 0 ≤ x ∧ x ≤ 1 ∧ y = x
  | b :: l, x, y => 0 ≤ x ∧ x ≤ 1 ∧ ∃ z, z ≤ b*x ∧ x ≤ b*z ∧
      1-z ≤ b*(1-x) ∧ 1-x ≤ b*(1-z) ∧ reachable l z y

private noncomputable def step (b x : ℝ) := min (b*x) (1-(1-x)/b)
private noncomputable def top : List ℝ → ℝ → ℝ
  | [], x => x
  | b :: l, x => top l (step b x)
private noncomputable def line (T A x : ℝ) := 1+(x*A^2-A)/T
private noncomputable def pref : List ℝ → Finset ℝ
  | [] => {1}
  | b :: l => insert 1 ((pref l).image (fun A ↦ b*A))

private theorem st (b x : ℝ) (hb : 1 ≤ b) (lo : 0 ≤ x) (hi : x ≤ 1) :
    x ≤ step b x ∧ step b x ≤ 1 ∧ step b x ≤ b*x ∧ 1-x ≤ b*(1-step b x) := by
  have bp : 0 < b := zero_lt_one.trans_le hb
  have h : (1-x)/b ≤ 1-x := by
    apply (div_le_iff₀ bp).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hb)]
  have right := min_le_right (b*x) (1-(1-x)/b)
  refine ⟨le_min (by nlinarith only [mul_nonneg lo (sub_nonneg.mpr hb)]) (by linarith only [h]),
    right.trans (by have := div_nonneg (sub_nonneg.mpr hi) bp.le; linarith),min_le_left ..,?_⟩
  rw [mul_comm]; apply (div_le_iff₀ bp).mp; dsimp [step]; linarith only [right]

private theorem monotoneTop (l : List ℝ) (legal : ∀ b ∈ l, 1 ≤ b) : Monotone (top l) := by
  induction l with
  | nil => exact monotone_id
  | cons b l ih =>
    intro x y xy; apply ih (fun a h ↦ legal a (List.mem_cons_of_mem _ h))
    have bp := zero_le_one.trans (legal b (by simp))
    exact min_le_min (mul_le_mul_of_nonneg_left xy bp)
      (sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub_left xy _) bp) _)

private theorem optimum (l : List ℝ) (legal : ∀ b ∈ l, 1 ≤ b) (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) :
    reachable l x (top l x) ∧ ∀ y, reachable l x y → y ≤ top l x := by
  induction l generalizing x with
  | nil => exact ⟨⟨lo,hi,rfl⟩, fun _ h ↦ h.2.2.le⟩
  | cons b l ih =>
    have hb := legal b (by simp); have tl := fun a h ↦ legal a (List.mem_cons_of_mem b h)
    obtain ⟨xz,z1,up,down⟩ := st b x hb lo hi
    have zp := lo.trans xz
    have inc : x ≤ b*step b x := by nlinarith only [xz,mul_nonneg (sub_nonneg.mpr hb) zp]
    have dec : 1-step b x ≤ b*(1-x) := by
      nlinarith only [xz,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hi)]
    refine ⟨⟨lo,hi,step b x,up,inc,dec,down,(ih tl _ zp z1).1⟩,?_⟩
    rintro y ⟨_,_,z,uz,_,_,dz,tail⟩
    have limits : 0 ≤ z ∧ z ≤ 1 := by cases l <;> exact ⟨tail.1,tail.2.1⟩
    have cap : z ≤ step b x := by
      apply le_min uz
      have k := (div_le_iff₀ (zero_lt_one.trans_le hb)).mpr (by linarith only [dz] : 1-x ≤ (1-z)*b)
      linarith only [k]
    exact ((ih tl z limits.1 limits.2).2 y tail).trans (monotoneTop l tl cap)

private theorem prodOne (l : List ℝ) (ok : ∀ b ∈ l, 1 ≤ b) : 1 ≤ l.prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    exact one_le_mul_of_one_le_of_one_le (ok b (by simp)) (ih (fun a h ↦ ok a (by simp [h])))

private theorem upper (l : List ℝ) (ok : ∀ b ∈ l, 1 ≤ b) (x : ℝ) :
    top l x ≤ 1-(1-x)/l.prod ∧ (1/2 ≤ x → top l x = 1-(1-x)/l.prod) := by
  induction l generalizing x with
  | nil => simp [top]
  | cons b l ih =>
    have hb := ok b (by simp); have bp := zero_lt_one.trans_le hb
    have tl := fun a h ↦ ok a (List.mem_cons_of_mem b h)
    have tp := zero_lt_one.trans_le (prodOne l tl)
    have z : step b x ≤ 1-(1-x)/b := min_le_right ..
    have k := (ih tl (step b x)).1
    have iden : 1-(1-(1-(1-x)/b))/l.prod = 1-(1-x)/(b*l.prod) := by field_simp; ring
    have h := sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub_left z 1) tp.le) 1
    refine ⟨k.trans (h.trans_eq iden),?_⟩
    intro half
    have e : step b x = 1-(1-x)/b := by
      apply min_eq_right; apply (le_of_mul_le_mul_right (a := b) _ bp)
      have pos : 0 ≤ (b+1)*x-1 := by
        nlinarith only [half,mul_nonneg (sub_nonneg.mpr hb) (show 0≤x by linarith)]
      field_simp; nlinarith only [mul_nonneg (sub_nonneg.mpr hb) pos]
    have half' : 1/2 ≤ 1-(1-x)/b := by
      apply (le_of_mul_le_mul_right (a := b) _ bp); field_simp; linarith
    change top l (step b x)=_; rw [e,(ih tl _).2 half',iden]; rfl

private theorem envelope (l : List ℝ) (ok : ∀ b ∈ l, 1 ≤ b) (x : ℝ) :
    (∀ A ∈ pref l, top l x ≤ line l.prod A x) ∧ ∃ A ∈ pref l, top l x = line l.prod A x := by
  classical
  induction l generalizing x with
  | nil => simp [pref, top, line]
  | cons b l ih =>
    have hb := ok b (by simp); have bp := zero_lt_one.trans_le hb
    have tl := fun a h ↦ ok a (List.mem_cons_of_mem b h)
    have tp := zero_lt_one.trans_le (prodOne l tl)
    have eq1 : line (b*l.prod) 1 x = 1-(1-x)/(b*l.prod) := by dsimp [line]; ring
    have eq2 A : line l.prod A (b*x) = line (b*l.prod) (b*A) x := by dsimp [line]; field_simp
    obtain ⟨ub,⟨a,ha,hit⟩⟩ := ih tl (step b x)
    refine ⟨?_,?_⟩
    · intro A hA; rcases mem_insert.mp hA with rfl|hA
      · rw [List.prod_cons,eq1]; exact (upper (b::l) ok x).1
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp hA; rw [List.prod_cons,←eq2]
        exact (ub t ht).trans (add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_right
          (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg t)) _) tp.le) _)
    · by_cases lo : b*x ≤ 1-(1-x)/b
      · refine ⟨b*a,mem_insert_of_mem (mem_image_of_mem _ ha),hit.trans ?_⟩
        rw [step,min_eq_left lo,eq2]; rfl
      · have z : 1/2 ≤ 1-(1-x)/b := by
          apply (le_of_mul_le_mul_right (a := b) _ bp); field_simp
          have gt : b*(b*x)>b*(1-(1-x)/b) := mul_lt_mul_of_pos_left (lt_of_not_ge lo) bp
          field_simp at gt
          have pos : 0 < (b-1)*((b+1)*x-1) := by linarith only [gt]
          have xp : 0 < (b+1)*x-1 := pos_of_mul_pos_right pos (sub_nonneg.mpr hb)
          by_contra! no
          have z := mul_lt_mul_of_pos_left (show x < 1-b/2 by linarith only [no])
            (show 0 < b+1 by linarith)
          nlinarith only [z,xp,mul_nonneg bp.le (sub_nonneg.mpr hb)]
        refine ⟨1,mem_insert_self ..,?_⟩
        change top l (step b x)=_
        rw [step,min_eq_right (le_of_not_ge lo),(upper l tl _).2 z,List.prod_cons,eq1]
        field_simp; ring

/-- **Equal-total likelihood budgets are ordered by their attainable binary-event readings.**
Two finite schedules of real factors at least one have the same total product. For
any initial event probability, record the largest terminal event probability possible
under each schedule; intermediate readings are hidden. The first largest value is at
least the second for every initial probability exactly when each cumulative product of
the first schedule, including the empty product, occurs in the second. Thus deleting
an intermediate product while retaining the overall budget can only enlarge the envelope,
and equality of the full envelopes identifies all distinct cumulative budgets. Neither
reported event changes nor the number of intermediate steps need be given.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan measures discrepancies through tests on events. The order
characterization for sequences of multiplicative constraints is proved here. -/
theorem domination (l m : List ℝ) (ll : ∀ b ∈ l, 1 ≤ b) (ml : ∀ b ∈ m, 1 ≤ b)
    (same : l.prod = m.prod) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ y, reachable m x y → ∃ z, reachable l x z ∧ y ≤ z) ↔
      (∀ u v : List ℝ, l = u++v → ∃ a b : List ℝ, m = a++b ∧ a.prod = u.prod) := by
  classical
  have prefixes (s : List ℝ) (t : ℝ) : t ∈ pref s ↔ ∃ a b : List ℝ, s=a++b ∧ a.prod=t := by
    induction s generalizing t with
    | nil => simp [pref]; aesop
    | cons c s ih =>
      constructor
      · intro ht; change t ∈ insert 1 ((pref s).image (fun A ↦ c*A)) at ht
        rcases mem_insert.mp ht with rfl|hx
        · exact ⟨[],c::s,rfl,rfl⟩
        · obtain ⟨A,hA,eqA⟩ := mem_image.mp hx; obtain ⟨a,b,e,pa⟩ := (ih A).mp hA
          exact ⟨c::a,b,by simp [e],by simpa only [List.prod_cons,pa] using eqA⟩
      · rintro ⟨a,b,e,rfl⟩; cases a with
        | nil => exact mem_insert_self ..
        | cons d a =>
          have z := List.cons.inj e; obtain ⟨rfl,rfl⟩ := z
          exact mem_insert_of_mem (mem_image_of_mem _ ((ih _).mpr ⟨a,b,rfl,rfl⟩))
  constructor
  · intro dom u v hu
    have mem := (prefixes l _).mpr ⟨u,v,hu,rfl⟩
    have unit : 1 ≤ u.prod :=
      prodOne u (fun a h ↦ ll a (by rw [hu]; exact List.mem_append_left _ h))
    let x : ℝ := 1/(2*u.prod)
    have xpos : 0<x := by dsimp [x]; positivity
    have xle : x≤1 := by dsimp [x]; apply (div_le_one (by positivity)).mpr; linarith
    obtain ⟨z,hz,le⟩ := dom x xpos.le xle _ (optimum m ml x xpos.le xle).1
    obtain ⟨A,am,hit⟩ := (envelope m ml x).2
    have cmp := le.trans (((optimum l ll x xpos.le xle).2 z hz).trans ((envelope l ll x).1 _ mem))
    rw [hit,same] at cmp; dsimp only [line] at cmp
    have tp := zero_lt_one.trans_le (prodOne m ml)
    have n := (div_le_div_iff_of_pos_right tp).mp (le_of_add_le_add_left cmp)
    dsimp [x] at n; field_simp [show 0<u.prod by linarith] at n
    have eq : A=u.prod := by nlinarith only [n,sq_nonneg (A-u.prod)]
    exact (prefixes m _).mp (eq ▸ am)
  · intro inc x lo hi y hy
    obtain ⟨A,al,hit⟩ := (envelope l ll x).2
    obtain ⟨u,v,e,eq⟩ := (prefixes l A).mp al
    have am := (prefixes m A).mpr (by obtain ⟨a,b,f,g⟩ := inc u v e; exact ⟨a,b,f,g.trans eq⟩)
    have mx := ((optimum m ml x lo hi).2 y hy).trans ((envelope m ml x).1 A am)
    exact ⟨_,(optimum l ll x lo hi).1,by rwa [hit,same]⟩

end MathlibExt.Probability.EventBudgetSchedule
