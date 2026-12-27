/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ACMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Group.WithOne.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FinCases

/-!
# AC-MATCHING belongs to NP

The certificate annotates the two prefix parses with numbered values. A value records a head
symbol and a list of smaller argument numbers, flattened at AC heads. The same variable always
has the same number. No array indexed by the whole variable set is required.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ACMatching

open FirstOrder FirstOrder.Language
open UnificationForFinitelyPresentedAlgebras (lang tokens)

private abbrev Input := ACMatchingInstance
private abbrev Word := List (ℕ × ℕ)
-- Each row carries the annotated word and the annotated words of its immediate children.
-- A label consists of the value number, the head index and the argument numbers.
private abbrev Label := ℕ × ℕ × List ℕ
private abbrev Entry := Word × Label
private abbrev Row := Entry × List Entry
private abbrev Table := List Row
private abbrev Ground (ar : List ℕ) := (lang ar).Term Empty

variable {ar ac : List ℕ} {α : Type} {n : ℕ}

private def parts (h : ℕ) (v : Label) : List ℕ := if v.2.1 = h then v.2.2 else [v.1]

private def Node (ar ac : List ℕ) (v : Label) (cs : List Label) : Prop :=
  ar[v.2.1]? = some cs.length ∧
    if v.2.1 ∈ ac then v.2.2.Perm (cs.flatMap (parts v.2.1)) else v.2.2 = cs.map Prod.fst

private def Local (i : Input) (T : Table) (r : Row) : Prop :=
  (∀ k ∈ r.1.2.2.2, k < r.1.2.1) ∧
  (r.1.2.2.1 ∈ i.2.1 → 0 < r.1.2.2.2.length) ∧
  ((∃ p ∈ r.1.1, r.1.1 = [(0, p.2)] ∧ p.2 < i.2.2.1) ∨
    (r.1.1 = (1, r.1.2.2.1) :: r.2.flatMap Prod.fst ∧
    (∀ e ∈ r.2, e ∈ T.map Prod.fst) ∧ Node i.1 i.2.1 r.1.2 (r.2.map Prod.snd)))

private def Valid (i : Input) (T : Table) : Prop :=
  (∀ k ∈ i.2.1, i.1[k]? = some 2) ∧ 0 ∈ i.1 ∧
  (∀ p ∈ i.2.2.2.2, p.1 = 1) ∧
  (∀ r ∈ T, Local i T r) ∧
  (∀ a ∈ T, ∀ b ∈ T, (a.1.2.1 = b.1.2.1 → a.1.2 = b.1.2) ∧
    (∀ p ∈ a.1.1, a.1.1 = [(0, p.2)] → a.1.1 = b.1.1 → a.1.2.1 = b.1.2.1)) ∧
  ∃ a ∈ T, ∃ b ∈ T, a.1.1 = i.2.2.2.1 ∧ b.1.1 = i.2.2.2.2 ∧ a.1.2.1 = b.1.2.1

private theorem tok_func (g : α → ℕ) (f : (lang ar).Functions n) (us : Fin n → (lang ar).Term α) :
    tokens g (.func f us) = (1, f.1.val) :: (List.ofFn us).flatMap (tokens g) := by
  simp [tokens, Term.listEncode, List.ofFn_eq_map, List.map_flatMap, List.flatMap_map]

private theorem arity (f : (lang ar).Functions n) : ar[f.1.val]? = some n := by
  rw [List.getElem?_eq_getElem f.1.isLt]
  exact congrArg some f.2

private theorem child_lt {β γ : Type} {l : List β} {x : β} (hx : x ∈ l) (g : β → List γ) :
    (g x).length < (l.flatMap g).length + 1 := by
  rw [List.length_flatMap]
  exact Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hx))

/-! ### Interpreting labels in the quotient of ground terms -/

private def rel (ar ac : List ℕ) : Setoid (Ground ar) where
  r := ACEquiv ac
  iseqv := ⟨fun x _ e _ _ _ => e.refl x, fun h _ e f a c => e.symm (h _ e f a c),
    fun h g _ e f a c => e.trans (h _ e f a c) (g _ e f a c)⟩

private abbrev Q (ar ac : List ℕ) := Quotient (rel ar ac)
private def cls (ac : List ℕ) (t : Ground ar) : Q ar ac := Quotient.mk _ t

private theorem congr_cls {f : (lang ar).Functions n} {u v : Fin n → Ground ar}
    (h : ∀ j, cls ac (u j) = cls ac (v j)) : cls ac (.func f u) = cls ac (.func f v) := by
  apply Quotient.sound
  change ACEquiv ac _ _
  intro R e F a c
  exact F f u v fun j => (show ACEquiv ac (u j) (v j) from Quotient.exact (h j)) R e F a c

private noncomputable def app (f : (lang ar).Functions n) (u : Fin n → Q ar ac) : Q ar ac :=
  cls ac (.func f fun j => (u j).out)

private theorem app_cls (f : (lang ar).Functions n) (u : Fin n → Ground ar) :
    app f (fun j => cls ac (u j)) = cls ac (.func f u) :=
  congr_cls fun _ => Quotient.out_eq _

private noncomputable def mul (f : (lang ar).Functions 2) (x y : Q ar ac) : Q ar ac :=
  cls ac (f.apply₂ x.out y.out)

private theorem mul_cls (f : (lang ar).Functions 2) (x y : Ground ar) :
    mul f (cls ac x) (cls ac y) = cls ac (f.apply₂ x y) := by
  apply congr_cls
  intro j
  fin_cases j <;> exact Quotient.out_eq _

@[instance_reducible]
private noncomputable def semi (f : (lang ar).Functions 2) (hf : f.1.val ∈ ac) :
    CommSemigroup (Q ar ac) where
  mul := mul f
  mul_assoc x y z := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    obtain ⟨z, rfl⟩ := Quotient.exists_rep z
    change mul f (mul f (cls ac x) (cls ac y)) (cls ac z) =
      mul f (cls ac x) (mul f (cls ac y) (cls ac z))
    rw [mul_cls, mul_cls, mul_cls, mul_cls]
    apply Quotient.sound
    exact fun _ e _ a _ => e.symm (a f hf x y z)
  mul_comm x y := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    change mul f (cls ac x) (cls ac y) = mul f (cls ac y) (cls ac x)
    rw [mul_cls, mul_cls]
    apply Quotient.sound
    exact fun _ _ _ _ c => c f hf x y

private def sym {h : ℕ} (e : ar[h]? = some n) : (lang ar).Functions n :=
  ⟨⟨h, (List.getElem?_eq_some_iff.mp e).choose⟩, (List.getElem?_eq_some_iff.mp e).choose_spec⟩

private theorem sym_eq (f : (lang ar).Functions n) : sym (arity f) = f := by
  exact Subtype.ext (Fin.ext rfl)

-- The adjoined identity accounts for the empty product. Unconstrained numbers may
-- have invalid descriptors; d makes their interpretation total.
private noncomputable def run (d : Q ar ac) (h : ℕ) (xs : List (Q ar ac)) : Q ar ac :=
  if ha : h ∈ ac ∧ ar[h]? = some 2 then
    letI := semi (sym ha.2) ha.1
    WithOne.unoneD d (xs.map WithOne.coe).prod
  else if he : ar[h]? = some xs.length then app (sym he) xs.get else d

private theorem run_ac (d : Q ar ac) (f : (lang ar).Functions 2) (hf : f.1.val ∈ ac)
    (xs : List (Q ar ac)) :
    letI := semi f hf
    run d f.1.val xs = WithOne.unoneD d (xs.map WithOne.coe).prod := by
  unfold run
  rw [dite_eq_left ⟨hf, arity f⟩]
  rfl

private theorem run_plain (d : Q ar ac) (f : (lang ar).Functions n) (hf : f.1.val ∉ ac)
    (u : Fin n → Q ar ac) : run d f.1.val (List.ofFn u) = app f u := by
  have e : ar[f.1.val]? = some (List.ofFn u).length := by rw [List.length_ofFn, arity]
  rw [run, dite_eq_right (fun h => hf h.1), dite_eq_left e]
  generalize hl : List.ofFn u = l at *
  have hn := congrArg List.length hl
  rw [List.length_ofFn] at hn
  subst n
  rw [show sym e = f from sym_eq f, show u = l.get from List.ofFn_injective (hl.trans
    (List.ofFn_get l).symm)]

private theorem prod_some {β : Type} [CommSemigroup β] (xs : List β) (hx : 0 < xs.length) :
    ∃ a : β, (xs.map WithOne.coe).prod = WithOne.coe a := by
  induction xs with
  | nil => simp at hx
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases h : xs = []
    · exact ⟨x, by simp [h]⟩
    obtain ⟨a, ha⟩ := ih (List.length_pos_iff.mpr h)
    exact ⟨x * a, by rw [ha, WithOne.coe_mul]⟩

private def Models (d : Q ar ac) (ρ : ℕ → Q ar ac) (v : Label) : Prop :=
  ρ v.1 = run d v.2.1 (v.2.2.map ρ) ∧ (v.2.1 ∈ ac → 0 < v.2.2.length)

private theorem prod_parts {d : Q ar ac} {ρ : ℕ → Q ar ac} {v : Label} (hv : Models d ρ v)
    (f : (lang ar).Functions 2) (hf : f.1.val ∈ ac) :
    letI := semi f hf
    (((parts f.1.val v).map ρ).map WithOne.coe).prod = WithOne.coe (ρ v.1) := by
  let _ := semi f hf
  by_cases he : v.2.1 = f.1.val
  · obtain ⟨a, ha⟩ := prod_some (v.2.2.map ρ) (by rw [List.length_map]; exact hv.2 (he ▸ hf))
    rw [parts, ite_eq_left he, hv.1, he, run_ac d f hf, ha, WithOne.unoneD_coe]
  · simp [parts, he]

private theorem eval_node {d : Q ar ac} {ρ : ℕ → Q ar ac} {v : Label}
    (f : (lang ar).Functions n) (he : v.2.1 = f.1.val) (cs : Fin n → Label)
    (ha : ∀ k ∈ ac, ar[k]? = some 2) (hn : Node ar ac v (List.ofFn cs))
    (hv : Models d ρ v) (hc : ∀ j, Models d ρ (cs j)) :
    ρ v.1 = app f (fun j => ρ (cs j).1) := by
  have hs := hn.2
  rw [hv.1, he]
  by_cases h : f.1.val ∈ ac
  · have en := Option.some.inj ((arity f).symm.trans (ha _ h))
    subst n
    let _ := semi f h
    rw [he, ite_eq_left h, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hs
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.succ_zero_eq_one] at hs
    rw [run_ac d f h, ((hs.map ρ).map WithOne.coe).prod_eq, List.map_append,
      List.map_append, List.prod_append, prod_parts (hc 0) f h, prod_parts (hc 1) f h,
      ← WithOne.coe_mul, WithOne.unoneD_coe]
    apply congr_cls
    intro j
    fin_cases j <;> rfl
  · rw [he, ite_eq_right h] at hs
    rw [hs, List.map_ofFn, List.map_ofFn, run_plain d f h]
    rfl

private noncomputable def denote (d : Q ar ac) (D : ℕ → Label) (k : ℕ) : Q ar ac :=
  run d (D k).2.1 ((D k).2.2.map fun a => if a < k then denote d D a else d)
termination_by k

private theorem denote_eq (d : Q ar ac) (D : ℕ → Label) {v : Label} (h : D v.1 = v)
    (hl : ∀ k ∈ v.2.2, k < v.1) : denote d D v.1 = run d v.2.1 (v.2.2.map (denote d D)) := by
  rw [denote, h]
  exact congrArg _ (List.map_congr_left fun k hk => ite_eq_left (hl k hk))

private theorem parse {i : Input} {T : Table} (ha : ∀ k ∈ i.2.1, i.1[k]? = some 2)
    (hl : ∀ r ∈ T, Local i T r) {d : Q i.1 i.2.1} {ρ : ℕ → Q i.1 i.2.1}
    (hm : ∀ r ∈ T, Models d ρ r.1.2) (g : α → ℕ) (σ : α → Ground i.1)
    {r : Row} (hr : r ∈ T)
    (hx : ∀ k, (0, k) ∈ r.1.1 → k < i.2.2.1 → ∀ b ∈ T, b.1.1 = [(0, k)] →
      ∃ a, g a = k ∧ cls i.2.1 (σ a) = ρ b.1.2.1) :
    ∃ t : (lang i.1).Term α, tokens g t = r.1.1 ∧ cls i.2.1 (t.subst σ) = ρ r.1.2.1 := by
  induction hlen : r.1.1.length using Nat.strong_induction_on generalizing r with
  | ind m ih =>
    rcases (hl r hr).2.2 with ⟨p, -, hp, hk⟩ | ⟨hw, hc, hn⟩
    · obtain ⟨a, ea, e⟩ := hx p.2 (by rw [hp]; simp) hk r hr hp
      exact ⟨.var a, by rw [hp, ← ea]; rfl, e⟩
    have sub (j : Fin r.2.length) : ∃ t : (lang i.1).Term α,
        tokens g t = (r.2.get j).1 ∧ cls i.2.1 (t.subst σ) = ρ (r.2.get j).2.1 := by
      have hj := List.get_mem r.2 j
      obtain ⟨b, hb, he⟩ := List.mem_map.mp (hc _ hj)
      rw [← he]
      refine ih _ ?_ hb ?_ rfl
      · rw [← hlen, hw, List.length_cons, he]
        exact child_lt hj Prod.fst
      · intro k hk
        apply hx
        rw [hw]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hj, he ▸ hk⟩)
    choose u hu hv using sub
    have e := hn.1
    rw [List.length_map] at e
    let f := sym e
    refine ⟨.func f u, ?_, ?_⟩
    · have eu : (List.ofFn u).map (tokens g) = r.2.map Prod.fst := by
        rw [List.map_ofFn, show tokens g ∘ u = Prod.fst ∘ r.2.get from funext hu,
          ← List.map_ofFn, List.ofFn_get]
      rw [tok_func, hw, List.flatMap_def, eu, List.flatMap_def]
      rfl
    · have hcs : List.ofFn (Prod.snd ∘ r.2.get) = r.2.map Prod.snd := by
        rw [← List.map_ofFn, List.ofFn_get]
      have mh (j : Fin r.2.length) : Models d ρ (r.2.get j).2 := by
        obtain ⟨b, hb, he⟩ := List.mem_map.mp (hc _ (List.get_mem r.2 j))
        rw [← he]
        exact hm b hb
      rw [Term.subst, ← app_cls, eval_node f rfl (Prod.snd ∘ r.2.get) ha
        (by rw [hcs]; exact hn) (hm r hr) mh]
      exact congrArg (app f) (funext hv)

private theorem subst_ground (t : Ground ar) : t.subst (Empty.elim : Empty → Ground ar) = t := by
  induction t with
  | var a => exact a.elim
  | func f u ih => rw [Term.subst, funext ih]

private theorem sound {i : Input} {T : Table} (h : Valid i T) :
    WellFormed i ∧ ACMatchingFeasible i := by
  classical
  obtain ⟨ha, hzero, hg, hl, hu, a, ha', b, hb, ea, eb, e⟩ := h
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hzero
  let d := cls i.2.1 (.func (sym hk) Fin.elim0)
  have select (j : ℕ) : ∃ v : Label, ∀ r ∈ T, r.1.2.1 = j → v = r.1.2 := by
    by_cases h : ∃ r ∈ T, r.1.2.1 = j
    · obtain ⟨r, hr, rfl⟩ := h
      exact ⟨r.1.2, fun s hs e => (hu r hr s hs).1 e.symm⟩
    · exact ⟨(0, 0, []), fun r hr e => (h ⟨r, hr, e⟩).elim⟩
  choose D hD using select
  let ρ := denote d D
  have hm (r : Row) (hr : r ∈ T) : Models d ρ r.1.2 :=
    ⟨denote_eq d D (hD _ r hr rfl) (hl r hr).1, (hl r hr).2.1⟩
  have assign (x : Fin i.2.2.1) : ∃ t : Ground i.1, ∀ r ∈ T, r.1.1 = [(0, x.val)] →
      cls i.2.1 t = ρ r.1.2.1 := by
    by_cases h : ∃ r ∈ T, r.1.1 = [(0, x.val)]
    · obtain ⟨r, hr, he⟩ := h
      refine ⟨(ρ r.1.2.1).out, fun s hs hs' => ?_⟩
      have ee := (hu r hr s hs).2 (0, x.val) (by simp [he]) he (he.trans hs'.symm)
      rw [ee]
      exact Quotient.out_eq _
    · exact ⟨d.out, fun r hr he => (h ⟨r, hr, he⟩).elim⟩
  choose σ hσ using assign
  obtain ⟨s, hs, vs⟩ := parse ha hl hm Fin.val σ ha' fun k _ hk r hr he =>
    ⟨⟨k, hk⟩, rfl, hσ ⟨k, hk⟩ r hr he⟩
  obtain ⟨t, ht, vt⟩ := parse ha hl hm Empty.elim Empty.elim hb (by
    intro k hk
    exact absurd (hg _ (eb ▸ hk)) (by simp))
  rw [subst_ground] at vt
  rw [e, ← vt] at vs
  exact ⟨⟨ha, ⟨s, hs.trans ea⟩, t, ht.trans eb⟩, s, hs.trans ea, t, ht.trans eb, σ,
    Quotient.exact vs⟩

/-! ### Naming the values of a matching pair -/

private def weight (t : Ground ar) := (tokens Empty.elim t).length

private theorem weight_func (f : (lang ar).Functions n) (u : Fin n → Ground ar) :
    weight (.func f u) = ((List.ofFn u).map weight).sum + 1 := by
  rw [weight, tok_func, List.length_cons, List.length_flatMap]
  rfl

private theorem weight_pos (t : Ground ar) : 0 < weight t := by
  cases t with
  | var a => exact a.elim
  | func f u => rw [weight_func]; omega

private theorem weight_child (f : (lang ar).Functions n) (u : Fin n → Ground ar) (j : Fin n) :
    weight (u j) < weight (.func f u) := by
  rw [weight_func]
  exact Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨j, rfl⟩)))

private theorem weight_eq {s t : Ground ar} (h : ACEquiv ac s t) : weight s = weight t := by
  refine h (fun a b => weight a = weight b) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ ?_ ?_ ?_
  · intro n f u v huv
    rw [weight_func, weight_func, List.map_ofFn, List.map_ofFn,
      show weight ∘ u = weight ∘ v from funext huv]
  · intro f _ u v w
    simp [Functions.apply₂, weight_func, List.ofFn_succ]
    omega
  · intro f _ u v
    simp [Functions.apply₂, weight_func, List.ofFn_succ]
    omega

-- For each weight reserve one slot per occurrence, plus a spare for factors that have
-- no row of their own. Only classes in S need distinct numbers at a fixed weight.
private noncomputable def num (S : List (Q ar ac)) (t : Ground ar) : ℕ := by
  classical
  exact weight t * (S.length + 1) + S.idxOf (cls ac t)

private theorem num_eq (S : List (Q ar ac)) {s t : Ground ar} (h : ACEquiv ac s t) :
    num S s = num S t := by
  classical
  have e : cls ac s = cls ac t := Quotient.sound h
  simp only [num, weight_eq h, e]

private theorem num_lt (S : List (Q ar ac)) {s t : Ground ar} (h : weight s < weight t) :
    num S s < num S t := by
  classical
  have h₁ := Nat.mul_le_mul_right (S.length + 1) h
  rw [Nat.succ_mul] at h₁
  have h₂ := List.idxOf_le_length (a := cls ac s) (l := S)
  unfold num
  omega

private theorem num_inj {S : List (Q ar ac)} {s t : Ground ar} (hs : cls ac s ∈ S)
    (ht : cls ac t ∈ S) (he : num S s = num S t) : ACEquiv ac s t := by
  classical
  have hw : weight s = weight t := le_antisymm
    (le_of_not_gt fun h => (num_lt S h).ne he.symm) (le_of_not_gt fun h => (num_lt S h).ne he)
  simp only [num, hw, Nat.add_left_cancel_iff] at he
  have h₁ := List.getElem?_idxOf hs
  have h₂ := List.getElem?_idxOf ht
  rw [he, h₂] at h₁
  exact Quotient.exact (Option.some.inj h₁.symm)

private def args (ac : List ℕ) (h : ℕ) (cs : List Label) : List ℕ :=
  if h ∈ ac then (↑(cs.flatMap (parts h)) : Multiset ℕ).sort else cs.map Prod.fst

private noncomputable def tag (S : List (Q ar ac)) : Ground ar → Label
  | .var a => a.elim
  | .func f u => (num S (.func f u), f.1.val, args ac f.1.val (List.ofFn fun j => tag S (u j)))

private theorem tag_id (S : List (Q ar ac)) (t : Ground ar) : (tag S t).1 = num S t := by
  cases t with
  | var a => exact a.elim
  | func => rw [tag]

private theorem tag_node (S : List (Q ar ac)) (f : (lang ar).Functions n) (u : Fin n → Ground ar) :
    Node ar ac (tag S (.func f u)) (List.ofFn fun j => tag S (u j)) := by
  rw [tag]
  refine ⟨by rw [List.length_ofFn]; exact arity f, ?_⟩
  dsimp only [args]
  split
  · exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  · rfl

private theorem parts_mul (S : List (Q ar ac)) (f : (lang ar).Functions 2) (hf : f.1.val ∈ ac)
    (x y : Ground ar) :
    (↑(parts f.1.val (tag S (f.apply₂ x y))) : Multiset ℕ) =
      ↑(parts f.1.val (tag S x)) + ↑(parts f.1.val (tag S y)) := by
  rw [Functions.apply₂, tag]
  simp only [parts, args, ↓reduceIte, hf, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [Multiset.sort_eq, Multiset.coe_add]

private theorem tag_eq (S : List (Q ar ac)) {s t : Ground ar} (h : ACEquiv ac s t) :
    tag S s = tag S t := by
  refine (h (fun u v => ACEquiv ac u v ∧ tag S u = tag S v)
    ⟨fun x => ⟨(rel ar ac).refl x, rfl⟩, fun h => ⟨(rel ar ac).symm h.1, h.2.symm⟩,
      fun h g => ⟨(rel ar ac).trans h.1 g.1, h.2.trans g.2⟩⟩ ?_ ?_ ?_).2
  · intro n f u v huv
    have e : ACEquiv ac (.func f u) (.func f v) := fun R r F a c =>
      F f u v fun j => (huv j).1 R r F a c
    refine ⟨e, ?_⟩
    simp only [tag, num_eq S e,
      show (fun j => tag S (u j)) = (fun j => tag S (v j)) from funext fun j => (huv j).2]
  · intro f hf x y z
    have e : ACEquiv ac (f.apply₂ x (f.apply₂ y z)) (f.apply₂ (f.apply₂ x y) z) :=
      fun _ _ _ a _ => a f hf x y z
    refine ⟨e, Prod.ext ((tag_id S _).trans ((num_eq S e).trans (tag_id S _).symm)) ?_⟩
    have he := parts_mul S f hf x (f.apply₂ y z)
    rw [parts_mul S f hf y z, ← add_assoc, ← parts_mul S f hf, ← parts_mul S f hf] at he
    simp only [Functions.apply₂, tag, args, hf, ↓reduceIte, parts] at he ⊢
    rw [Multiset.sort_eq, Multiset.sort_eq] at he
    exact Prod.ext rfl (congrArg (fun m : Multiset ℕ => m.sort (· ≤ ·)) he)
  · intro f hf x y
    have e : ACEquiv ac (f.apply₂ x y) (f.apply₂ y x) := fun _ _ _ _ c => c f hf x y
    refine ⟨e, Prod.ext ((tag_id S _).trans ((num_eq S e).trans (tag_id S _).symm)) ?_⟩
    have he := parts_mul S f hf x y
    rw [add_comm, ← parts_mul S f hf] at he
    simp only [Functions.apply₂, tag, args, hf, ↓reduceIte, parts] at he ⊢
    rw [Multiset.sort_eq, Multiset.sort_eq] at he
    exact Prod.ext rfl (congrArg (fun m : Multiset ℕ => m.sort (· ≤ ·)) he)

private theorem tag_spec (ha : ∀ k ∈ ac, ar[k]? = some 2) (S : List (Q ar ac)) (t : Ground ar) :
    let v := tag S t
    (∀ k ∈ v.2.2, k < v.1) ∧ (v.2.1 ∈ ac → 0 < v.2.2.length) ∧
      v.2.2.length ≤ weight t ∧ v.2.1 < ar.length := by
  induction t with
  | var a => exact a.elim
  | @func n f u ih =>
    let cs := List.ofFn fun j => tag S (u j)
    have hs (j : Fin n) : (tag S (u j)).1 < (tag S (.func f u)).1 := by
      rw [tag_id, tag_id]
      exact num_lt S (weight_child f u j)
    have hh : (tag S (.func f u)).2.1 = f.1.val := by rw [tag]
    have hn := (tag_node S f u).2
    rw [hh] at hn
    dsimp only
    rw [hh]
    by_cases h : f.1.val ∈ ac
    · rw [ite_eq_left h] at hn
      have hp (j : Fin n) : 0 < (parts f.1.val (tag S (u j))).length ∧
          (parts f.1.val (tag S (u j))).length ≤ weight (u j) := by
        unfold parts
        split
        next he => exact ⟨(ih j).2.1 (he ▸ h), (ih j).2.2.1⟩
        next => exact ⟨by simp, weight_pos _⟩
      refine ⟨?_, ?_, ?_, f.1.isLt⟩
      · intro k hk
        obtain ⟨v, hv, hk⟩ := List.mem_flatMap.mp (hn.mem_iff.mp hk)
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
        unfold parts at hk
        split at hk
        · exact lt_trans ((ih j).1 k hk) (hs j)
        · exact (List.mem_singleton.mp hk) ▸ hs j
      · intro _
        have en := Option.some.inj ((arity f).symm.trans (ha _ h))
        let j : Fin n := ⟨0, by omega⟩
        rw [hn.length_eq]
        have hj : tag S (u j) ∈ cs := List.mem_ofFn.mpr ⟨j, rfl⟩
        have hb := child_lt hj (parts f.1.val)
        exact (hp j).1.trans_le (Nat.le_of_lt_succ hb)
      · rw [hn.length_eq, List.length_flatMap, weight_func, List.map_ofFn, List.map_ofFn,
          List.ofFn_eq_map, List.ofFn_eq_map]
        exact le_trans (List.sum_le_sum fun j _ => (hp j).2) (Nat.le_succ _)
    · rw [ite_eq_right h] at hn
      refine ⟨?_, fun he => (h he).elim, ?_, f.1.isLt⟩
      · intro k hk
        rw [hn, List.map_ofFn] at hk
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hk
        exact hs j
      · rw [hn, List.length_map, List.length_ofFn, weight_func]
        have hle : ((List.ofFn u).map fun _ => (1 : ℕ)).sum ≤ ((List.ofFn u).map weight).sum :=
          List.sum_le_sum fun x _ => weight_pos x
        rw [List.map_const', List.sum_replicate, List.length_ofFn, smul_eq_mul, mul_one] at hle
        exact hle.trans (Nat.le_succ _)

private def forest (t : (lang ar).Term α) : List ((lang ar).Term α) :=
  match t with
  | .var a => [.var a]
  | .func f u => .func f u :: (List.finRange _).flatMap fun j => forest (u j)

private theorem root_mem (t : (lang ar).Term α) : t ∈ forest t := by
  cases t <;> simp [forest]

private theorem forest_length (g : α → ℕ) (t : (lang ar).Term α) :
    (forest t).length = (tokens g t).length := by
  induction t with
  | var => rfl
  | @func n f u ih =>
    rw [forest, tok_func, List.length_cons, List.length_cons, List.length_flatMap,
      List.length_flatMap, List.ofFn_eq_map, List.map_map]
    exact congrArg (fun l : List ℕ => l.sum + 1) (List.map_congr_left fun j _ => ih j)

private theorem below {t z : (lang ar).Term α} (hz : z ∈ forest t) (g : α → ℕ)
    (σ : α → Ground ar) : (tokens g z).length ≤ (tokens g t).length ∧
      weight (z.subst σ) ≤ weight (t.subst σ) ∧ ∀ v ∈ forest z, v ∈ forest t := by
  induction t with
  | var a =>
    simp only [forest, List.mem_singleton] at hz
    subst z
    exact ⟨le_rfl, le_rfl, fun _ => id⟩
  | @func n f u ih =>
    rw [forest, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨le_rfl, le_rfl, fun _ => id⟩
    obtain ⟨j, hj, he⟩ := List.mem_flatMap.mp hz
    obtain ⟨h₁, h₂, h₃⟩ := ih j he
    refine ⟨h₁.trans ?_, h₂.trans ?_, fun v hv => ?_⟩
    · rw [tok_func, List.length_cons]
      exact (child_lt (List.mem_ofFn.mpr ⟨j, rfl⟩) (tokens g)).le
    · rw [Term.subst]
      exact (weight_child f (fun k => (u k).subst σ) j).le
    · rw [forest]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hj, h₃ v hv⟩)

private def children : (lang ar).Term α → List ((lang ar).Term α)
  | .var _ => []
  | .func _ u => List.ofFn u

private theorem child_mem {t z : (lang ar).Term α} (hz : z ∈ children t) : z ∈ forest t := by
  cases t with
  | var => simp [children] at hz
  | func f u =>
    rw [children] at hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    rw [forest]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, by simp, root_mem _⟩)

private theorem ground_info (t : Ground ar) (σ : Fin n → Ground ar) :
    0 ∈ ar ∧ (∀ p ∈ tokens Empty.elim t, p.1 = 1) ∧
    (t.relabel Empty.elim).subst σ = t ∧
    tokens (Fin.val : Fin n → ℕ) (t.relabel Empty.elim) = tokens Empty.elim t := by
  induction t with
  | var a => exact a.elim
  | @func l f u ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases l with
      | zero => exact List.mem_iff_getElem?.mpr ⟨_, arity f⟩
      | succ => exact (ih 0).1
    · rw [tok_func]
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact (ih j).2.1 p h
    · rw [Term.relabel, Term.subst, funext fun j => (ih j).2.2.1]
    · rw [Term.relabel, tok_func, tok_func, List.ofFn_eq_map, List.ofFn_eq_map,
        List.flatMap_map, List.flatMap_map]
      exact congrArg _ (List.flatMap_congr fun j _ => (ih j).2.2.2)

private abbrev Pattern (ar : List ℕ) (n : ℕ) := (lang ar).Term (Fin n)

private noncomputable def entry (S : List (Q ar ac)) (σ : Fin n → Ground ar) (t : Pattern ar n) :
    Entry := (tokens Fin.val t, tag S (t.subst σ))

private noncomputable def row (S : List (Q ar ac)) (σ : Fin n → Ground ar) (t : Pattern ar n) :
    Row := (entry S σ t, (children t).map (entry S σ))

private theorem tok_var {t : Pattern ar n} {k : ℕ} (he : tokens Fin.val t = [(0, k)]) :
    ∃ a, t = .var a ∧ a.val = k := by
  cases t with
  | var a => exact ⟨a, rfl, by simpa [tokens, Term.listEncode] using he⟩
  | func f u => simp [tok_func] at he

private theorem complete {i : Input} (ha : ∀ k ∈ i.2.1, i.1[k]? = some 2) (h₀ : 0 ∈ i.1)
    (hg : ∀ p ∈ i.2.2.2.2, p.1 = 1) (s t : Pattern i.1 i.2.2.1)
    (hs : tokens Fin.val s = i.2.2.2.1) (ht : tokens Fin.val t = i.2.2.2.2)
    (σ : Fin i.2.2.1 → Ground i.1) (h : ACEquiv i.2.1 (s.subst σ) (t.subst σ)) :
    let L := forest s ++ forest t
    let S := L.map fun z => cls i.2.1 (z.subst σ)
    Valid i (L.map (row S σ)) := by
  intro L S
  have closed {z u} (hz : z ∈ L) (hu : u ∈ children z) : u ∈ L := by
    rcases List.mem_append.mp hz with h | h
    · exact List.mem_append_left _ ((below h Fin.val σ).2.2 u (child_mem hu))
    · exact List.mem_append_right _ ((below h Fin.val σ).2.2 u (child_mem hu))
  refine ⟨ha, h₀, hg, ?_, ?_, row S σ s, List.mem_map_of_mem (List.mem_append_left _ (root_mem s)),
    row S σ t, List.mem_map_of_mem (List.mem_append_right _ (root_mem t)), hs, ht,
    congrArg Prod.fst (tag_eq S h)⟩
  · intro r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    have spec := tag_spec ha S (z.subst σ)
    refine ⟨spec.1, spec.2.1, ?_⟩
    cases z with
    | var a => exact .inl ⟨(0, a.val), by change _ ∈ [_]; simp, rfl, a.isLt⟩
    | func f u =>
      right
      simp only [row, entry, children, Term.subst, tok_func, List.flatMap_map, List.map_map]
      refine ⟨?_, ?_, ?_⟩
      · rw [tag]
      · intro e he
        obtain ⟨z, hz', rfl⟩ := List.mem_map.mp he
        exact List.mem_map_of_mem (closed hz hz')
      · rw [List.map_ofFn]
        exact tag_node S f (fun j => (u j).subst σ)
  · intro a ha' b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    simp only [row, entry]
    constructor
    · intro he
      rw [tag_id, tag_id] at he
      exact tag_eq S (num_inj (S := S) (List.mem_map_of_mem hx) (List.mem_map_of_mem hy) he)
    · intro p _ ep eq
      obtain ⟨a, rfl, ea⟩ := tok_var ep
      obtain ⟨b, rfl, eb⟩ := tok_var (eq.symm.trans ep)
      rw [Fin.ext (ea.trans eb.symm)]

/-! ### Decoded polynomial-time tests -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MultipleDepotVehicleScheduling (Calc Test decodeAppend decodePair)
open MaximumWeightConnectedSubgraph (length_encode_list_le size_decodeNat_le)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section
variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private theorem negTest {P : A → Prop} (h : Test P) : Test (fun a => ¬ P a) := by
  obtain ⟨_, hp, he⟩ := h
  exact ⟨_, polyNotB hp, fun hx => by simp [← he hx]⟩

private theorem impTest {P R : A → Prop} (hp : Test P) (hr : Test R) : Test (fun a => P a → R a) :=
  (negTest (hp.and (negTest hr))).congr fun _ => by simp

private theorem orTest {P R : A → Prop} (hp : Test P) (hr : Test R) : Test (fun a => P a ∨ R a) :=
  (impTest (negTest hp) hr).congr fun _ => by tauto

private theorem exTest {f : A → List B} (hf : Calc f) {P : A → B → Prop}
    (hp : Test (fun q : A × B => P q.1 q.2)) : Test (fun a => ∃ b ∈ f a, P a b) :=
  (negTest (hf.all (P := fun a b => ¬ P a b) (negTest hp))).congr fun _ => by simp

private theorem consCalc {f : A → B} {g : A → List B} (hf : Calc f) (hg : Calc g) :
    Calc fun a => f a :: g a := by
  obtain ⟨_, hu, h⟩ := hf.single
  obtain ⟨_, hv, k⟩ := hg
  exact ⟨_, polyAppend hu hv, fun hx => decodeAppend (h hx) (k hx)⟩

private theorem getTest {f : A → List ℕ} {g v : A → ℕ} (hf : Calc f) (hg : Calc g) (hv : Calc v) :
    Test fun a => (f a)[g a]? = some (v a) := by
  refine ((hg.lt hf.length).and ((hf.getD hg 0).eq hv)).congr fun a => ?_
  by_cases h : g a < (f a).length <;> simp [h]

private def EqTest (B : Type) [BitstringEncoding B] : Prop :=
  Test (fun p : B × B => p.1 = p.2)

private theorem equal {f g : A → B} (he : EqTest B) (hf : Calc f) (hg : Calc g) :
    Test fun a => f a = g a := by
  obtain ⟨_, hp, h⟩ := he
  obtain ⟨_, hu, k⟩ := hf.pair hg
  exact ⟨_, hu.comp hp, fun hx => h (k hx)⟩

private theorem eqNat : EqTest ℕ :=
  (Calc.ident (A := ℕ × ℕ)).fst.eq Calc.ident.snd

private theorem eqPair (hb : EqTest B) (hc : EqTest C) : EqTest (B × C) := by
  have q := Calc.ident (A := (B × C) × B × C)
  exact ((equal hb q.fst.fst q.snd.fst).and (equal hc q.fst.snd q.snd.snd)).congr
    fun _ => Prod.ext_iff.symm

private theorem eqList [Inhabited B] (hb : EqTest B) : EqTest (List B) := by
  have q := Calc.ident (A := List B × List B)
  have z := Calc.ident (A := (List B × List B) × ℕ)
  let P (a : List B × List B) (k : ℕ) := a.1.getD k default = a.2.getD k default
  have t := q.fst.forIndices (P := P) (equal hb (z.fst.fst.getD z.snd default)
    (z.fst.snd.getD z.snd default))
  refine ((q.fst.length.eq q.snd.length).and t).congr fun ⟨x, y⟩ => ?_
  change (x.length = y.length ∧ ∀ k < x.length, x.getD k default = y.getD k default) ↔ x = y
  constructor
  · rintro ⟨hl, h⟩
    exact List.ext_getElem hl fun k hk hk' => by
      simpa only [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] using h k hk
  · rintro rfl
    simp

private theorem memTest {f : A → B} {g : A → List B} (he : EqTest B) (hf : Calc f) (hg : Calc g) :
    Test fun a => f a ∈ g a := by
  have t := Calc.ident (A := A × B)
  exact (exTest hg (P := fun a b => b = f a) (equal he t.snd (t.fst.comp hf))).congr
    fun _ => by simp

private theorem nodeTest {ar ac : A → List ℕ} {v : A → Label} {cs : A → List Label}
    (har : Calc ar) (hac : Calc ac) (hv : Calc v) (hc : Calc cs) :
    Test fun a => Node (ar a) (ac a) (v a) (cs a) := by
  have z := Calc.ident (A := A × Label)
  have h := hv.snd.fst
  have b := memTest eqNat h hac
  have p := hc.flatMap (g := fun a => parts (v a).2.1)
    ((z.snd.snd.fst.eq (z.fst.comp h)).branch z.snd.snd.snd z.snd.fst.single)
  have c := hc.map (g := fun _ => Prod.fst) z.snd.fst
  refine (getTest har h hc.length).and ?_
  refine ((impTest b (hv.snd.snd.perm p)).and
    (impTest (negTest b) (equal (eqList eqNat) hv.snd.snd c))).congr fun a => ?_
  split <;> simp_all only [not_true_eq_false, not_false_eq_true, true_implies, false_implies,
    and_true, true_and]

end

private theorem eqWord : EqTest Word := eqList (eqPair eqNat eqNat)
private theorem eqLabel : EqTest Label := eqPair eqNat (eqPair eqNat (eqList eqNat))
private abbrev Check := Input × Table

private theorem localTest : Test (fun q : Check × Row => Local q.1.1 q.1.2 q.2) := by
  have q := Calc.ident (A := Check × Row)
  have v := q.snd.fst.snd
  have i := q.fst.fst
  have word := q.snd.fst.fst
  have z := Calc.ident (A := (Check × Row) × ℕ)
  have p := Calc.ident (A := (Check × Row) × ℕ × ℕ)
  have e := Calc.ident (A := (Check × Row) × Entry)
  have entries := q.fst.snd.map (g := fun _ => Prod.fst)
    (Calc.ident (A := (Check × Row) × Row)).snd.fst
  have tokens' := q.snd.snd.flatMap (g := fun _ => Prod.fst) e.snd.fst
  have labels := q.snd.snd.map (g := fun _ => Prod.snd) e.snd.snd
  unfold Local
  refine (v.snd.snd.all (z.snd.lt (z.fst.comp v.fst))).and
    ((impTest (memTest eqNat v.snd.fst i.snd.fst) ((Calc.const 0).lt v.snd.snd.length)).and
      (orTest (exTest word ?_) ((equal eqWord word (consCalc ((Calc.const 1).pair v.snd.fst)
        tokens')).and ((q.snd.snd.all ?_).and (nodeTest i.fst i.snd.fst v labels)))))
  · exact (equal eqWord (p.fst.comp word) ((Calc.const 0).pair p.snd.snd).single).and
      (p.snd.snd.lt (p.fst.comp i.snd.snd.fst))
  · exact memTest (eqPair eqWord eqLabel) e.snd (e.fst.comp entries)

private theorem validTest : Test (fun q : Check => Valid q.1 q.2) := by
  have q := Calc.ident (A := Check)
  have p := Calc.ident (A := Check × ℕ × ℕ)
  have k := Calc.ident (A := Check × ℕ)
  have r := Calc.ident (A := Check × Row)
  have z := Calc.ident (A := (Check × Row) × Row)
  have a := z.fst.snd.fst
  have b := z.snd.fst
  have u := Calc.ident (A := ((Check × Row) × Row) × ℕ × ℕ)
  unfold Valid
  refine (q.fst.snd.fst.all (getTest k.fst.fst.fst k.snd (Calc.const 2))).and
    ((memTest eqNat (Calc.const 0) q.fst.fst).and
      ((q.fst.snd.snd.snd.snd.all (p.snd.fst.eq (Calc.const 1))).and
        ((q.snd.all localTest).and ((q.snd.all (r.fst.snd.all ?_)).and
          (exTest q.snd (exTest r.fst.snd ?_))))))
  · exact (impTest (a.snd.fst.eq b.snd.fst) (equal eqLabel a.snd b.snd)).and
      (a.fst.all (impTest (equal eqWord (u.fst.comp a.fst) ((Calc.const 0).pair u.snd.snd).single)
        (impTest (equal eqWord (u.fst.comp a.fst) (u.fst.comp b.fst))
          ((u.fst.comp a.snd.fst).eq (u.fst.comp b.snd.fst)))))
  · have w := z.fst.fst.fst.snd.snd.snd
    exact (equal eqWord a.fst w.fst).and ((equal eqWord b.fst w.snd).and (a.snd.fst.eq b.snd.fst))

private abbrev Bits := List Bool

private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i T, bitDecode x = some i ∧ bitDecode w = some T ∧ Valid i T := by
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have t := polyDecodable_list (polyDecodable_prod n n)
  have e := polyDecodable_prod t (polyDecodable_prod n (polyDecodable_prod n l))
  have hd : PolyDecodable Check := polyDecodable_prod
    (polyDecodable_prod l (polyDecodable_prod l (polyDecodable_prod n (polyDecodable_prod t t))))
    (polyDecodable_list (polyDecodable_prod e (polyDecodable_list e)))
  obtain ⟨f, hf, he⟩ := validTest
  let test (s : Bits) := (bitDecode (α := Check) s).isSome && f s
  refine ⟨fun p => test (delimit p.1 ++ p.2), ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hp := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
    apply polyFromRaw (combine Bool.and (hd _ hp) (hp.comp hf))
    rintro ⟨x, w⟩
    have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, test]
  · simp only [test, Bool.and_eq_true, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨i, T⟩, h⟩, h'⟩
      obtain ⟨hx, hw⟩ := decode_pair_fields h
      exact ⟨i, T, by simpa using hx, by simpa using hw, (he h).mp h'⟩
    · rintro ⟨i, T, hx, hw, h⟩
      have ht := decodePair hx hw
      exact ⟨⟨_, ht⟩, (he ht).mpr h⟩

/-! ### Size of a successful certificate -/

private theorem input_bounds {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.2.1.size ≤ x.length ∧
      i.2.2.2.1.length + i.2.2.2.2.length ≤ x.length := by
  obtain ⟨a, r, rfl, ha, hr⟩ := decoded_pair_parts hx
  obtain ⟨b, s, rfl, -, hs⟩ := decoded_pair_parts hr
  obtain ⟨c, t, rfl, hc, ht⟩ := decoded_pair_parts hs
  obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts ht
  have hn : i.2.2.1.size ≤ c.length + 1 := by
    rw [← show Computability.decodeNat c = i.2.2.1 from Option.some.inj hc]
    exact size_decodeNat_le _
  refine ⟨(decoded_list_length_le ha).trans ?_, hn.trans ?_,
    (Nat.add_le_add (decoded_list_length_le hu) (decoded_list_length_le hv)).trans ?_⟩ <;>
    simp only [List.length_append, length_delimit] <;> omega

private theorem pair_bound {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {p : A × B} {a b : ℕ} (ha : (bitEncode p.1).length ≤ a) (hb : (bitEncode p.2).length ≤ b) :
    (bitEncode p).length ≤ 2 * a + 1 + b := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length ≤ _
  rw [List.length_append, length_delimit]
  omega

private theorem list_bound {A : Type} [BitstringEncoding A] {l : List A} {k m : ℕ}
    (hl : l.length ≤ k) (hm : ∀ a ∈ l, (bitEncode a).length ≤ m) :
    (bitEncode l).length ≤ k * (2 * m + 1) :=
  (length_encode_list_le m l hm).trans (Nat.mul_le_mul_right _ hl)

private theorem token_bound {m : ℕ} (ha : ar.length ≤ m) (hn : n.size ≤ m)
    (t : Pattern ar n) : ∀ p ∈ tokens Fin.val t, (bitEncode p).length ≤ 2 * 1 + 1 + m := by
  have one : (bitEncode (1 : ℕ)).length ≤ 1 := by decide
  induction t with
  | var x =>
    change ∀ p ∈ [(0, x.val)], _
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    refine pair_bound (show (bitEncode (0 : ℕ)).length ≤ 1 by decide) ?_
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size x.isLt.le).trans hn
  | func f u ih =>
    rw [tok_func]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · refine pair_bound one ?_
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr ((f.1.isLt.trans_le ha).trans Nat.lt_two_pow_self)
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact ih j p h

private noncomputable def bound : Polynomial ℕ :=
  let x := Polynomial.X
  let two := Polynomial.C 2
  let k := x * (x + 1) + x
  let w := x * (two * (two * 1 + 1 + x) + 1)
  let v := two * k + 1 + (two * x + 1 + x * (two * k + 1))
  let e := two * w + 1 + v
  x * (two * (two * e + 1 + x * (two * e + 1)) + 1)

private theorem short {i : Input} {x : Bits} (hx : bitDecode x = some i)
    (ha : ∀ k ∈ i.2.1, i.1[k]? = some 2) (σ : Fin i.2.2.1 → Ground i.1)
    (s t : Pattern i.1 i.2.2.1) (hs : tokens Fin.val s = i.2.2.2.1)
    (ht : tokens Fin.val t = i.2.2.2.2) (h : weight (s.subst σ) = i.2.2.2.2.length)
    (ht' : weight (t.subst σ) = i.2.2.2.2.length) :
    let L := forest s ++ forest t
    let S := L.map fun z => cls i.2.1 (z.subst σ)
    (bitEncode (L.map (row S σ))).length ≤ bound.eval x.length := by
  classical
  intro L S
  obtain ⟨har, hn, hw⟩ := input_bounds hx
  have hl : L.length ≤ x.length := by
    rw [List.length_append, forest_length Fin.val, forest_length Fin.val, hs, ht]
    exact hw
  have hS : S.length ≤ x.length := by rw [List.length_map]; exact hl
  have limits (z) (hz : z ∈ L) : (tokens Fin.val z).length ≤ x.length ∧
      weight (z.subst σ) ≤ x.length ∧ ∀ u ∈ forest z, u ∈ L := by
    rcases List.mem_append.mp hz with hs' | ht''
    · obtain ⟨a, b, c⟩ := below hs' Fin.val σ
      rw [hs] at a
      rw [h] at b
      exact ⟨by omega, by omega, fun u hu => List.mem_append_left _ (c u hu)⟩
    · obtain ⟨a, b, c⟩ := below ht'' Fin.val σ
      rw [ht] at a
      rw [ht'] at b
      exact ⟨by omega, by omega, fun u hu => List.mem_append_right _ (c u hu)⟩
  let m := x.length
  let k := m * (m + 1) + m
  let w := m * (2 * (2 * 1 + 1 + m) + 1)
  let v := 2 * k + 1 + (2 * m + 1 + m * (2 * k + 1))
  have ent (z) (hz : z ∈ L) : (bitEncode (entry S σ z)).length ≤ 2 * w + 1 + v := by
    obtain ⟨a, b, -⟩ := limits z hz
    obtain ⟨hk, -, hc, hd⟩ := tag_spec ha S (z.subst σ)
    have hi : (tag S (z.subst σ)).1 ≤ k := by
      rw [tag_id, num]
      exact Nat.add_le_add (Nat.mul_le_mul b (Nat.succ_le_succ hS)) (List.idxOf_le_length.trans hS)
    have sz {p q : ℕ} (hp : p ≤ q) : (bitEncode p).length ≤ q := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr (hp.trans_lt Nat.lt_two_pow_self)
    exact pair_bound (list_bound a (token_bound har hn z)) (pair_bound (sz hi)
      (pair_bound (sz (hd.le.trans har)) (list_bound (hc.trans b) fun j hj =>
        sz ((hk j hj).le.trans hi))))
  simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  refine list_bound (by rw [List.length_map]; exact hl) ?_
  intro r hr
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
  refine pair_bound (ent z hz) (list_bound ?_ ?_)
  · change ((children z).map _).length ≤ _
    rw [List.length_map]
    apply le_trans _ (limits z hz).1
    cases z with
    | var => exact Nat.zero_le _
    | func f u =>
      rw [children, tok_func, List.length_cons, List.length_flatMap]
      have e (y : Pattern i.1 i.2.2.1) : 1 ≤ (tokens Fin.val y).length := by
        cases y with
        | var => exact le_rfl
        | func => rw [tok_func, List.length_cons]; omega
      have h' : ((List.ofFn u).map fun _ => (1 : ℕ)).sum ≤
          ((List.ofFn u).map fun y => (tokens Fin.val y).length).sum :=
        List.sum_le_sum fun y _ => e y
      rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h'
      exact h'.trans (Nat.le_succ _)
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    exact ent u ((limits z hz).2.2 u (child_mem hu))

/-- **AC-MATCHING belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem acMatching_mem_NP :
    acMatchingDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hp, hv⟩ := verifier
  refine ⟨bound, v, hp, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [acMatchingDec, hx, hv]
  | some i =>
    simp only [acMatchingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨ha, -⟩, s, hs, t, ht, σ, h⟩
      obtain ⟨h₀, hg, he, htok⟩ := ground_info t σ
      rw [ht] at htok hg
      have hw : weight t = i.2.2.2.2.length := congrArg List.length ht
      have h' : ACEquiv i.2.1 (s.subst σ) ((t.relabel Empty.elim).subst σ) := he.symm ▸ h
      have ok := complete ha h₀ hg s _ hs htok σ h'
      have len := short hx ha σ s _ hs htok ((weight_eq h).trans hw) (by rw [he, hw])
      exact ⟨_, len, (hv _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _, ok⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨j, T, hj, -, hT⟩ := (hv x w).mp h
      obtain rfl := Option.some.inj (hx.symm.trans hj)
      exact sound hT

end MetaMathlibExt.Complexity.NPComplete.ACMatching
