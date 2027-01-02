/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.VarietyIdentitiesSharedDefs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.RingTheory.NonUnitalSubring.Basic

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.List.Sublists
import Mathlib.GroupTheory.Exponent

/-!
# A length-shortening identity for finite rings

Among sufficiently many partial products two coincide. The intervening factors can be deleted
without changing that value. Multiplying the differences for all candidate deletions turns
this assignment-dependent coincidence into one polynomial identity.
-/

namespace MathlibExt.Algebra.FiniteRingFiniteBasis

open MathlibExt.Algebra.VarietyIdentitiesShared

private theorem pump {α R : Type} [Finite R] (step : R → α → R) (a : R) (l : List α)
    (h : Nat.card R ≤ l.length) : ∃ s : List α, s.Sublist l ∧ s.length < l.length ∧
      s.foldl step a = l.foldl step a := by
  let instR : Fintype R := Fintype.ofFinite R
  let f (i : Fin (l.length + 1)) := (l.take i).foldl step a
  obtain ⟨u, v, huv, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega)
  wlog lt : u < v generalizing u v with ih
  · exact ih v u (Ne.symm huv) eq.symm (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm huv))
  refine ⟨l.take u ++ l.drop v, ?_, ?_, ?_⟩
  · have ht : (l.take u).Sublist (l.take v) := by
      simpa [List.take_take, Nat.min_eq_left lt.le] using (List.take_sublist (l := l.take v) u)
    simpa using ht.append_right (l.drop v)
  · simp only [List.length_append, List.length_take, List.length_drop]
    have hu := u.isLt
    have hv := v.isLt
    change u.val < v.val at lt
    omega
  · calc
      _ = (l.drop v).foldl step (f u) := List.foldl_append
      _ = (l.drop v).foldl step (f v) := congrArg (fun b => (l.drop v).foldl step b) eq
      _ = _ := by simp only [f, ← List.foldl_append, List.take_append_drop]

private def cuts (k : ℕ) := ((List.range k).sublists.filter (fun t => t.length < k)).zipIdx

private def segment {R : Type} [Mul R] (x : ℕ → R) (s : List ℕ) :=
  s.foldl (fun a i => a * x (i + 1)) (x 0)

private def prefixVal {R : Type} [Mul R] [Sub R] (k : ℕ) (x : ℕ → R) :=
  (cuts k).foldl (fun a t => a * (segment x (List.range k) - segment x t.1) * x (k + 1 + t.2))
    (x (k + 1 + (cuts k).length))

private theorem has_cut {R : Type} [NonUnitalRing R] [Finite R] (x : ℕ → R) (k : ℕ)
    (hk : Nat.card R ≤ k) : ∃ t ∈ cuts k, segment x t.1 = segment x (List.range k) := by
  obtain ⟨s, hs, hl, he⟩ := pump (fun a i => a * x (i + 1)) (x 0) (List.range k) (by simpa)
  have hmem : s ∈ ((List.range k).sublists.filter (fun t => t.length < k)) := by
    simpa using And.intro hs hl
  have hfst : s ∈ (cuts k).map Prod.fst := by simpa [cuts] using hmem
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hfst
  exact ⟨t, ht, he⟩

private theorem fold_kill {R I : Type} [NonUnitalRing R] (l : List I) (v u : I → R)
    (a : R) (h : a = 0 ∨ ∃ i ∈ l, v i = 0) : l.foldl (fun b i => b * v i * u i) a = 0 := by
  induction l generalizing a with
  | nil => simpa using h
  | cons i l ih =>
    apply ih
    rcases h with rfl | ⟨j, hj, hz⟩
    · exact Or.inl (by simp)
    · rcases List.mem_cons.mp hj with rfl | ht
      · exact Or.inl (by simp [hz])
      · exact Or.inr ⟨j, ht, hz⟩

private theorem prefixVal_zero (R : Type) [NonUnitalRing R] [Finite R] (k : ℕ)
    (hk : Nat.card R ≤ k) (x : ℕ → R) : prefixVal k x = 0 := by
  obtain ⟨t, ht, he⟩ := has_cut x k hk
  exact fold_kill _ _ _ _ (Or.inr ⟨t, ht, sub_eq_zero.mpr he.symm⟩)

private noncomputable def gen (i : ℕ) : RingWord := MonoidAlgebra.ofMagma ℤ _ (FreeSemigroup.of i)

private theorem map_fold {R T α : Type} (f : R → T) (s : R → α → R) (t : T → α → T)
    (h : ∀ b i, f (s b i) = t (f b) i) (b : R) (l : List α) :
    f (l.foldl s b) = l.foldl t (f b) := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons, ih, h]

private noncomputable abbrev ev {R : Type} [NonUnitalRing R] (x : ℕ → R) :=
  MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift x)

private theorem eval_gen {R : Type} [NonUnitalRing R] (x : ℕ → R) (i : ℕ) : ev x (gen i) = x i :=
  DFunLike.congr_fun ((MonoidAlgebra.liftMagma ℤ).symm_apply_apply (FreeSemigroup.lift x))
    (FreeSemigroup.of i)

private theorem eval_prefixVal {R : Type} [NonUnitalRing R] (x : ℕ → R) (k : ℕ) :
    ev x (prefixVal k gen) = prefixVal k x := by
  have hseg (l : List ℕ) : ev x (segment gen l) = segment x l := by
    unfold segment
    rw [map_fold (ev x) _ (fun a i => a * x (i + 1)) (by
      intro b i
      rw [map_mul, eval_gen]), eval_gen]
  unfold prefixVal
  rw [map_fold (ev x) _ (fun a t => a * (segment x (List.range k) - segment x t.1) * x (k+1+t.2))
    (by intro b t; rw [map_mul, map_mul, map_sub, hseg, hseg, eval_gen]), eval_gen]

private theorem prefixLaw (A : Type) [NonUnitalRing A] [Finite A] :
    IsRingIdentity A (prefixVal (Nat.card A) gen) := fun x =>
  (eval_prefixVal x _).trans (prefixVal_zero A _ le_rfl x)

private abbrev Block (α : Type) (w : ℕ) := Fin w → α

private def literal {α : Type} {w : ℕ} (b : Block α w × α) : List α := List.ofFn b.1 ++ [b.2]

private theorem chop {α : Type} (w t : ℕ) (l : List α) (h : t * (w + 1) ≤ l.length) :
    ∃ (v : List (Block α w × α)) (s : List α), v.length = t ∧ l = v.flatMap literal ++ s := by
  induction t generalizing l with
  | zero => exact ⟨[], l, rfl, rfl⟩
  | succ t ih =>
    rw [Nat.succ_mul] at h
    have hw : w < l.length := by omega
    let b (i : Fin w) := l[i.val]'(i.isLt.trans hw)
    have hb : List.ofFn b = l.take w := by
      apply List.ext_getElem
      · simp [List.length_take, hw.le]
      · intro i h₁ h₂
        simp [b]
    obtain ⟨v, s, hv, eq⟩ := ih (l.drop (w + 1)) (by rw [List.length_drop]; omega)
    refine ⟨(b, l[w]) :: v, s, by simp [hv], ?_⟩
    change l = ((List.ofFn b ++ [l[w]]) ++ v.flatMap literal) ++ s
    rw [List.append_assoc, hb, ← eq, List.take_concat_get' l w hw, List.take_append_drop]

private def expanded {α : Type} (b : List α) (g : α × List α) := b ++ g.1 :: g.2

private theorem extract {α : Type} [DecidableEq α] {w : ℕ} (b : Block α w) (r : ℕ)
    (v : List (Block α w × α)) (tail : List α) (h : r ≤ (v.map Prod.fst).count b) :
    ∃ (p : List α) (g : List (α × List α)), g.length = r ∧
      v.flatMap literal ++ tail = p ++ g.flatMap (expanded (List.ofFn b)) := by
  induction v generalizing r with
  | nil => exact ⟨tail, [], by symm; simpa using h, by simp⟩
  | cons u v ih =>
    cases r with
    | zero => exact ⟨_, [], rfl, (List.append_nil _).symm⟩
    | succ r =>
      by_cases hu : u.1 = b
      · obtain ⟨p, g, hg, he⟩ := ih r (by simpa [hu] using h)
        refine ⟨[], (u.2, p) :: g, by simp [hg], ?_⟩
        simpa only [List.flatMap_cons, literal, expanded, hu, List.nil_append, List.append_assoc,
          List.cons_append] using congrArg (fun t => List.ofFn b ++ u.2 :: t) he
      · obtain ⟨p, g, hg, he⟩ := ih (r + 1) (by simpa [hu] using h)
        exact ⟨literal u ++ p, g, hg, by simp only [List.flatMap_cons, List.append_assoc, he]⟩

/-- **Repeated blocks with nonempty gaps in long words.** For every finite alphabet and every pair
of natural numbers $w,r$, all sufficiently long words have a prefix followed by $r$ copies of a
single block of length $w$, each followed by a nonempty gap. The gaps may contain any letters.

Source: [A. A. Iskander, *The radical in ring varieties* (§1)][iskander1977radical] motivates the
local finiteness application; the word estimate here is by counting disjoint windows. -/
public theorem exists_repeated_blocks (α : Type) [Finite α] (w r : ℕ) :
    ∃ L : ℕ, ∀ l : List α, L ≤ l.length → ∃ (b : Fin w → α) (p : List α) (g : List (α × List α)),
      g.length = r ∧ l = p ++ g.flatMap (fun v => List.ofFn b ++ v.1 :: v.2) := by
  classical
  let instA : Fintype α := Fintype.ofFinite α
  let t := Fintype.card (Block α w) * r + 1
  refine ⟨t * (w + 1), ?_⟩
  intro l hl
  obtain ⟨v, s, hv, he⟩ := chop w t l hl
  have hsum : ∑ b : Block α w, (v.map Prod.fst).count b = v.length := by
    clear he hv
    induction v with
    | nil => simp
    | cons a v ih => simp [List.count_cons, Finset.sum_add_distrib, ih]
  have hex : ∃ b : Block α w, r ≤ (v.map Prod.fst).count b := by
    by_contra! h
    have hle := Finset.sum_le_sum fun (b : Block α w) (_ : b ∈ Finset.univ) => (h b).le
    rw [hsum, hv] at hle
    simp [t] at hle
  obtain ⟨b, hb⟩ := hex
  obtain ⟨p, g, hg, hh⟩ := extract b r v s hb
  exact ⟨b, p, g, hg, he.trans hh⟩

private def act {α R : Type} [NonUnitalRing R] (x : α → R) (s : List α) : R →+ R :=
  AddMonoidHom.mk' (fun a => s.foldl (fun b i => b * x i) a) fun a b => by
    induction s generalizing a b with
    | nil => rfl
    | cons i s ih => simp only [List.foldl_cons, add_mul, ih]

private def val {α R : Type} [NonUnitalRing R] (x : α → R) (w : α × List α) := act x w.2 (x w.1)

private def seq {α : Type} (w : α × List α) := w.1 :: w.2

private theorem act_append {α R : Type} [NonUnitalRing R] (x : α → R) (l m : List α) (a : R) :
    act x (l ++ m) a = act x m (act x l a) := List.foldl_append

private theorem act_mul {α R : Type} [NonUnitalRing R] (x : α → R) (l : List α) (a b : R) :
    act x l (a * b) = a * act x l b := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    change act x l (a * b * x i) = a * act x l (b * x i)
    rw [mul_assoc, ih]

private theorem act_seq {α R : Type} [NonUnitalRing R] (x : α → R) (a : R) (w : α × List α) :
    act x (seq w) a = a * val x w := act_mul x _ _ _

private structure Row (α : Type) where
  big : α × List α
  small : α × List α
  gap : α × List α

private def Row.full {α : Type} (r : Row α) := seq r.big ++ seq r.gap
private def Row.short {α : Type} (r : Row α) := seq r.small ++ seq r.gap

private def diffs {α R : Type} [NonUnitalRing R] (x : α → R) (v : List (Row α)) : R →+ R :=
  act (fun r : Row α => (val x r.big - val x r.small) * val x r.gap) v

private theorem correction {α R : Type} [NonUnitalRing R] (x : α → R) (a : R) (H : AddSubgroup R)
    (n : ℕ) (shorter : ∀ l : List α, l.length < n → act x l a ∈ H) (v : List (Row α))
    (len : ∀ r ∈ v, r.short.length < r.full.length) (p : List α)
    (bound : p.length + (v.flatMap Row.full).length ≤ n) :
    act x (p ++ v.flatMap Row.full) a - diffs x v (act x p a) ∈ H := by
  induction v generalizing p with
  | nil => simpa only [List.flatMap_nil, List.append_nil, diffs, act, AddMonoidHom.mk'_apply,
      List.foldl_nil, sub_self] using H.zero_mem
  | cons r v ih =>
    have shorterRow := len r List.mem_cons_self
    have tailLen (t : Row α) (ht : t ∈ v) := len t (List.mem_cons_of_mem _ ht)
    simp only [List.flatMap_cons, List.length_append] at bound
    have long := ih tailLen (p ++ r.full) (by simp only [List.length_append]; omega)
    have small := ih tailLen (p ++ r.short) (by simp only [List.length_append]; omega)
    have hs := shorter ((p ++ r.short) ++ v.flatMap Row.full) (by
      simp only [List.length_append]; omega)
    have hd : diffs x v (act x (p ++ r.short) a) ∈ H := by
      simpa only [sub_sub_cancel] using H.sub_mem hs small
    have hsum := H.add_mem long hd
    simp only [List.flatMap_cons, List.append_assoc] at hsum ⊢
    have he : diffs x (r :: v) (act x p a) = diffs x v (act x (p ++ r.full) a) -
        diffs x v (act x (p ++ r.short) a) := by
      change diffs x v (act x p a * ((val x r.big - val x r.small) * val x r.gap)) = _
      rw [← map_sub]
      simp only [Row.full, Row.short, act_append, act_seq, sub_mul, mul_sub, mul_assoc]
    rw [he]
    convert hsum using 1
    abel

private theorem fold_congr {α R : Type} (s t : R → α → R) (l : List α)
    (h : ∀ i ∈ l, ∀ a, s a i = t a i) (a : R) : l.foldl s a = l.foldl t a := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, h i List.mem_cons_self]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _

private theorem shorten_window {α R : Type} [NonUnitalRing R] (k : ℕ)
    (ok : IsRingIdentity R (prefixVal k gen)) (b : Block α (k + 1)) (p : List α)
    (g : List (α × List α)) (hg : g.length = (cuts k).length) (x : α → R) (a : R)
    (H : AddSubgroup R) (n : ℕ) (shorter : ∀ l : List α, l.length < n → act x l a ∈ H)
    (bound : (p ++ g.flatMap (expanded (List.ofFn b))).length ≤ n) :
    act x (p ++ g.flatMap (expanded (List.ofFn b))) a ∈ H := by
  let letter (i : ℕ) := if h : i < k + 1 then b ⟨i, h⟩ else b 0
  let word (s : List ℕ) := (b 0, s.map fun i => letter (i + 1))
  have full : seq (word (List.range k)) = List.ofFn b := by
    apply List.ext_getElem
    · simp [seq, word]
    · intro i hi hj
      cases i with
      | zero => simp [seq, word]
      | succ i => simp [seq, word, letter, show i < k by simpa using hj]
  let gap (i : ℕ) := g[i]?.getD (b 0, [])
  let row (t : List ℕ × ℕ) : Row α := ⟨word (List.range k), word t.1, gap t.2⟩
  let v := (cuts k).map row
  have gaps : (cuts k).map (fun t => gap t.2) = g := by
    apply List.ext_getElem
    · simpa only [List.length_map] using hg.symm
    · intro i hi hj
      simp [cuts, gap, hj]
  have flat : v.flatMap Row.full = g.flatMap (expanded (List.ofFn b)) := by
    rw [← gaps]
    simp only [v, List.flatMap_map, row, Row.full, full, expanded]
    rfl
  have good (t : List ℕ × ℕ) (ht : t ∈ cuts k) :
      t.2 < (cuts k).length ∧ t.1.Sublist (List.range k) ∧ t.1.length < k := by
    have hit := List.mem_zipIdx' ht
    have m : t.1 ∈ ((List.range k).sublists.filter (fun s => s.length < k)) :=
      hit.2 ▸ List.getElem_mem _
    exact ⟨by simpa only [cuts, List.length_zipIdx] using hit.1, by simpa using m⟩
  have hlen (r : Row α) (hr : r ∈ v) : r.short.length < r.full.length := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    simpa [row, Row.short, Row.full, word, seq] using (good t ht).2.2
  let y (i : ℕ) := if i < k + 1 then x (letter i) else
    if i = k + 1 + (cuts k).length then act x p a else val x (gap (i - (k + 1)))
  have sg (s : List ℕ) (hs : s.Sublist (List.range k)) : segment y s = val x (word s) := by
    change s.foldl _ (y 0) = (s.map _).foldl _ (x (b 0))
    rw [List.foldl_map]
    have h₀ : y 0 = x (b 0) := by simp [y, letter]
    rw [h₀]
    apply fold_congr
    intro i hi u
    have lt := List.mem_range.mp (hs.subset hi)
    simp [y, lt]
  have hgval (i : ℕ) (hi : i < (cuts k).length) : y (k + 1 + i) = val x (gap i) := by
    simp [y, Nat.ne_of_lt hi, show ¬ k + 1 + i ≤ k by omega]
  have hz : diffs x v (act x p a) = 0 := by
    have orig := (eval_prefixVal y k).symm.trans (ok y)
    unfold prefixVal at orig
    rw [show y (k + 1 + (cuts k).length) = act x p a by
      simp [y, show ¬ k + 1 + (cuts k).length ≤ k by omega]] at orig
    apply Eq.trans _ orig
    change ((cuts k).map row).foldl _ _ = _
    rw [List.foldl_map]
    apply fold_congr
    intro t ht u
    have ht' := good t ht
    rw [sg _ (List.Sublist.refl _), sg _ ht'.2.1, hgval _ ht'.1]
    exact (mul_assoc ..).symm
  have hc := correction x a H n shorter v hlen p (by simpa [flat] using bound)
  simpa only [flat, hz, sub_zero] using hc

private theorem closure_finite {R : Type} [NonUnitalRing R] (k : ℕ)
    (ok : IsRingIdentity R (prefixVal k gen)) (n : ℕ) (hn : 0 < n) (tors : ∀ x : R, n • x = 0)
    (s : Finset R) : Finite (NonUnitalSubring.closure (s : Set R)) := by
  classical
  obtain ⟨L, pack⟩ := exists_repeated_blocks s (k + 1) (cuts k).length
  let x : s → R := Subtype.val
  let B := (i : Fin L) × (s × (Fin i.val → s))
  let t (b : B) := act x (List.ofFn b.2.2) (x b.2.1)
  let H := AddSubgroup.closure (Set.range t)
  have words (j : s) (l : List s) : act x l (x j) ∈ H := by
    induction h : l.length using Nat.strong_induction_on generalizing l with
    | ind z ih =>
      by_cases hz : z < L
      · apply AddSubgroup.subset_closure
        refine ⟨⟨⟨l.length, h ▸ hz⟩, j, l.get⟩, ?_⟩
        simp [t]
      · obtain ⟨b, p, g, hg, he⟩ := pack l (by omega)
        rw [he]
        apply shorten_window k ok b p g hg x (x j) H z (fun l hl => ih _ hl l rfl)
        exact (congrArg List.length he).symm.le.trans h.le
  have prodWords (u : R) (hu : u ∈ Subsemigroup.closure (s : Set R)) :
      ∃ (j : s) (l : List s), u = act x l (x j) := by
    induction hu using Subsemigroup.closure_induction with
    | mem a ha => exact ⟨⟨a, ha⟩, [], rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨j, l, rfl⟩ := ha
      obtain ⟨i, m, rfl⟩ := hb
      exact ⟨j, l ++ i :: m, by rw [act_append]; exact (act_mul x m _ (x i)).symm⟩
  have incl : AddSubgroup.closure (Subsemigroup.closure (s : Set R) : Set R) ≤ H := by
    rw [AddSubgroup.closure_le]
    intro u hu
    obtain ⟨j, l, rfl⟩ := prodWords u hu
    exact words j l
  have fgH : AddGroup.FG H := (AddGroup.fg_iff_addSubgroup_fg H).mpr
    ((AddSubgroup.fg_iff H).mpr ⟨_, rfl, Set.finite_range t⟩)
  have finiteH : Finite H := AddCommGroup.finite_of_fg_isAddTorsion H fun v =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext (tors v)⟩
  let embed (u : NonUnitalSubring.closure (s : Set R)) : H :=
    ⟨u.val, incl (NonUnitalSubring.mem_closure_iff.mp u.property)⟩
  exact Finite.of_injective embed fun _ _ h => Subtype.ext (congrArg (fun v : H => v.val) h)

/-- **A finite ring satisfies a finite set of identities with locally finite models.** For every
finite associative ring $A$, there are finitely many polynomial identities of $A$ such that in
any associative ring satisfying them, the subring generated by any finite set is finite. All
rings and generated subrings are taken without a required multiplicative identity; polynomials
have integer coefficients and zero constant term.

Source: [A. A. Iskander, *The radical in ring varieties* (§1, p. 291)][iskander1977radical]
recalls a criterion for local finiteness using an additive exponent and a one-variable power
identity. The proof here instead constructs a prefix-deletion identity: when a long word contains
enough copies of the same block, the identity reduces it to an integer sum of shorter words. -/
public theorem exists_locally_finite_tests (A : Type) [NonUnitalRing A] [Finite A] :
    ∃ B : Finset RingWord, (∀ f ∈ B, IsRingIdentity A f) ∧ ∀ (R : Type) [NonUnitalRing R],
      (∀ f ∈ B, IsRingIdentity R f) → ∀ s : Finset R,
        Finite (NonUnitalSubring.closure (s : Set R)) := by
  classical
  let k := Nat.card A
  let n := AddMonoid.exponent A
  let q : RingWord := n • gen 0
  let F := prefixVal k gen
  have hq {R : Type} [NonUnitalRing R] (x : ℕ → R) : ev x q = n • x 0 := by
    rw [show q = n • gen 0 from rfl, map_nsmul, eval_gen]
  refine ⟨{q, F}, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact fun x => (hq x).trans (AddMonoid.exponent_nsmul_eq_zero _)
    · exact (Finset.mem_singleton.mp hf) ▸ prefixLaw A
  · intro R instR ok
    apply closure_finite k (ok F (by simp)) n
      (Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite)
    intro a
    exact (hq (fun _ => a)).symm.trans (ok q (by simp) (fun _ => a))

end MathlibExt.Algebra.FiniteRingFiniteBasis
