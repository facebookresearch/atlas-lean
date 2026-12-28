/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.CookLevin
import Mathlib.Data.Finset.Sort

/-!
# MINIMUM SUFFICIENT REASON for decision trees belongs to NP

Guess a list of features and a common class. A walk follows the given example at fixed
features and visits both children elsewhere. Freeness lets us realise either choice of an
unfixed feature without changing the result below it.

To implement the walk with polynomial-time frame loops, the certificate also records one
row per tree token: a reachability bit and the raw preorder segment of that subtree. Even
unreachable rows must check the tree syntax and freeness. Each internal row must find two
child rows whose segments concatenate to its tail. Thus dependencies strictly shorten the
segment, and the checks need neither a trusted ordering nor a recursive machine.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTrees

open StatMech.OSSS
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF
open FrameLoop StreamScan ClosureCertificatesRaw
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Tok := Bool × ℕ
private abbrev Tree (n : ℕ) := DecisionTree (Fin n)

variable {n : ℕ}

/-! ### Preorder segments and free trees -/

private def tokens : Tree n → List Tok
  | .leaf b => [(false, b.toNat)]
  | .node e l r => (true, e.val) :: (tokens l ++ tokens r)

private theorem parse_tokens (t : Tree n) (rest : List Tok) (fuel : ℕ)
    (h : (tokens t).length ≤ fuel) : parse n fuel (tokens t ++ rest) = some (t, rest) := by
  induction t generalizing rest fuel with
  | leaf b => cases fuel <;> cases b <;> simp_all [tokens, parse]
  | node e l r il ir =>
    simp only [tokens, List.length_cons, List.length_append] at h
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [tokens, List.cons_append, List.append_assoc, parse, dite_eq_left e.isLt,
        il (tokens r ++ rest) f (by omega), ir rest f (by omega)]

private theorem tokens_of_parse {fuel : ℕ} {ts rest : List Tok} {t : Tree n}
    (h : parse n fuel ts = some (t, rest)) : ts = tokens t ++ rest := by
  induction fuel generalizing ts t rest with
  | zero => simp [parse] at h
  | succ f ih =>
    match ts with
    | [] => simp [parse] at h
    | (false, 0) :: xs | (false, 1) :: xs => rw [parse] at h; cases h; rfl
    | (false, _ + 2) :: xs => simp [parse] at h
    | (true, j) :: xs =>
      rw [parse] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      next l ys hl =>
        split at h <;> try contradiction
        next r zs hr =>
          cases h
          simp only [tokens, List.cons_append, List.append_assoc, ih hl, ih hr]

private theorem mem_features (t : Tree n) (e : Fin n) :
    e ∈ features t ↔ (true, e.val) ∈ tokens t := by
  induction t with
  | leaf => simp [features, tokens]
  | node j l r il ir => simp [features, tokens, il, ir, Fin.val_inj]

private theorem eval_update (t : Tree n) (y : Fin n → Bool) (e : Fin n) (b : Bool)
    (h : e ∉ features t) : t.eval (Function.update y e b) = t.eval y := by
  induction t with
  | leaf => rfl
  | node j l r il ir =>
    simp only [features, Finset.mem_insert, Finset.mem_union, not_or] at h
    rw [DecisionTree.eval, DecisionTree.eval, Function.update_of_ne (Ne.symm h.1),
      il h.2.1, ir h.2.2]

private def step (active fixed value branch : Bool) : Bool :=
  active && (!fixed || value == branch)

private def Walk (s : Finset (Fin n)) (x : Fin n → Bool) (c : Bool) : Bool → Tree n → Prop
  | a, .leaf b => a = true → b = c
  | a, .node e l r => Walk s x c (step a (decide (e ∈ s)) (x e) true) l ∧
      Walk s x c (step a (decide (e ∈ s)) (x e) false) r

private theorem walk_iff (s : Finset (Fin n)) (x : Fin n → Bool) (c a : Bool)
    (t : Tree n) (h : IsFree t) :
    Walk s x c a t ↔ (a = true → ∀ y, (∀ j ∈ s, y j = x j) → t.eval y = c) := by
  induction t generalizing a with
  | leaf b =>
    exact ⟨fun hb ha _ _ => hb ha, fun hb ha => hb ha x (fun _ _ => rfl)⟩
  | node e l r il ir =>
    obtain ⟨hl, hr, fl, fr⟩ := (show e ∉ features l ∧ e ∉ features r ∧ IsFree l ∧ IsFree r by
      simpa [IsFree] using h)
    rw [Walk, il _ fl, ir _ fr]
    constructor
    · rintro ⟨left, right⟩ ha y hy
      rw [DecisionTree.eval]
      cases he : y e with
      | true => exact left (by simp [step, ha]; grind) y hy
      | false => exact right (by simp [step, ha]; grind) y hy
    · intro hv
      have branch (b : Bool) (hb : step a (decide (e ∈ s)) (x e) b = true)
          (y : Fin n → Bool) (hy : ∀ j ∈ s, y j = x j) :
          (if b then l.eval y else r.eval y) = c := by
        simp only [step, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, beq_iff_eq] at hb
        have hu : ∀ j ∈ s, Function.update y e b j = x j := by
          intro j hj
          by_cases hj' : j = e
          · subst j
            rw [Function.update_self, (hb.2.resolve_left (not_not.mpr hj)).symm]
          · rw [Function.update_of_ne hj', hy j hj]
        simpa only [DecisionTree.eval, Function.update_self, eval_update l y e b hl,
          eval_update r y e b hr] using hv hb.1 _ hu
      exact ⟨branch true, branch false⟩

/-! ### Raw segments retain even noncanonical encodings of numbers -/

private theorem uncons {u : Bits} {ts : List Tok} (hd : bitDecode u = some ts) (hu : u ≠ []) :
    ∃ p v t rest, u = delimit p ++ v ∧ ts = t :: rest ∧
      bitDecode p = some t ∧ bitDecode v = some rest := by
  cases h : undelimit u with
  | none => rw [decode_list_none_of_undelimit_none hu h] at hd; contradiction
  | some pair =>
    obtain ⟨p, v⟩ := pair
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h
    rw [decode_list_delimit] at hd
    obtain ⟨t, ht, hrest⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp hrest
    exact ⟨p, v, t, rest, rfl, rfl, ht, hr⟩

private theorem decode_nil {u : Bits} (hd : bitDecode u = some ([] : List Tok)) : u = [] := by
  by_contra h
  obtain ⟨_, _, _, _, _, he, _⟩ := uncons hd h
  contradiction

private theorem decode_append {u v : Bits} {l r : List Tok}
    (hl : bitDecode u = some l) (hr : bitDecode v = some r) :
    bitDecode (u ++ v) = some (l ++ r) := by
  induction l generalizing u with
  | nil => rw [decode_nil hl]; exact hr
  | cons t l ih =>
    obtain ⟨p, w, _, _, rfl, he, hp, hw⟩ := uncons hl (by rintro rfl; cases hl)
    cases he
    rw [List.append_assoc, decode_list_delimit, hp, ih hw]
    rfl

private theorem decode_split {u : Bits} {l r : List Tok} (h : bitDecode u = some (l ++ r)) :
    ∃ v w : Bits, u = v ++ w ∧ bitDecode v = some l ∧ bitDecode w = some r := by
  induction l generalizing u with
  | nil => exact ⟨[], u, rfl, rfl, h⟩
  | cons t l ih =>
    obtain ⟨p, z, _, _, rfl, he, hp, hz⟩ := uncons h (by rintro rfl; cases h)
    cases he
    obtain ⟨v, w, rfl, hv, hw⟩ := ih hz
    refine ⟨delimit p ++ v, w, (List.append_assoc ..).symm, ?_, hw⟩
    rw [decode_list_delimit, hp, hv]
    rfl

/-! ### Local checks on the traversal trace -/

private def joinTest (q r : Bits) : Bool :=
  let l := firstFrame q
  decide (l.headD false :: r.headD false :: (l.tail ++ r.tail) = afterFrame q)

private def findRight (q l : Bits) : Bool :=
  anyF joinTest (delimit l ++ afterFrame q) (firstFrame q)

private def children (table : Bits) (a b : Bool) (tail : Bits) : Bool :=
  anyF findRight (delimit table ++ a :: b :: tail) table

private theorem children_iff {table tail : Bits} {rs : List Bits} {a b : Bool}
    (ht : undelimitBlocks table = some rs) :
    children table a b tail = true ↔ ∃ l ∈ rs, ∃ r ∈ rs,
      l.headD false = a ∧ r.headD false = b ∧ l.tail ++ r.tail = tail := by
  simp [children, findRight, joinTest, anyF, ht]

private def fresh (j tail : Bits) : Bool :=
  allF (fun e p => !((firstFrame p).headD false &&
    decide (decodeNat (afterFrame p) = decodeNat e))) j tail

private theorem fresh_iff {tail : Bits} {ts : List Tok} (hd : bitDecode tail = some ts)
    (j : Bits) : fresh j tail = true ↔ (true, decodeNat j) ∉ ts := by
  unfold fresh
  rw [allF_decode hd (Q := fun t => !(t.1 && decide (t.2 = decodeNat j)))]
  · simp only [List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_false_iff_not]
    constructor
    · exact fun h hm => h _ hm rfl rfl
    · rintro h ⟨b, k⟩ hm rfl rfl
      exact h hm
  · rintro p ⟨b, k⟩ hp
    obtain ⟨hb, hk⟩ := decode_pair_fields hp
    rw [bool_eq_of_decode hb, (Option.some.inj hk : decodeNat (afterFrame p) = k)]
    rfl

private def row (x s : Bits) (c : Bool) (table r : Bits) : Bool :=
  let a := r.headD false
  let u := r.tail
  let p := firstFrame u
  let v := afterFrame u
  let j := afterFrame p
  let fixed := natMemRaw s j
  let value := (frameAt j x).headD false
  (bitDecode (α := List Tok) u).isSome && !u.isEmpty &&
    if (firstFrame p).headD false then
      frameLt j x && fresh j v &&
        children table (step a fixed value true) (step a fixed value false) v
    else v.isEmpty && decide (decodeNat j < decodeNat [false]) &&
      (!a || (decide (decodeNat [] < decodeNat j) == c))

private def selected (n : ℕ) (js : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun e => e.val ∈ js

private theorem row_node {x s p v table : Bits} {bs : Bits} {js : List ℕ} {a c : Bool}
    {ts : List Tok} {e : Fin bs.length} (hx : bitDecode x = some bs)
    (hs : bitDecode s = some js) (hp : bitDecode p = some (true, e.val))
    (hv : bitDecode v = some ts) :
    row x s c table (a :: (delimit p ++ v)) = true ↔
      (true, e.val) ∉ ts ∧ children table
        (step a (decide (e ∈ selected bs.length js)) (bs.get e) true)
        (step a (decide (e ∈ selected bs.length js)) (bs.get e) false) v = true := by
  obtain ⟨hb, hj⟩ := decode_pair_fields hp
  have he : decodeNat (afterFrame p) = e.val := Option.some.inj hj
  have hval : frameAt (afterFrame p) x = [bs.get e] := by
    rw [bool_eq_of_decode (frameAt_decode hx (j := afterFrame p) (by rw [he]; exact e.isLt))]
    simp [he]
  have hsel : natMemRaw s (afterFrame p) = decide (e ∈ selected bs.length js) := by
    rw [natMemRaw_eq hs, he, Bool.eq_iff_iff]
    simp [selected]
  have hne : (delimit p ++ v).isEmpty = false := by cases p <;> rfl
  simp only [row, List.tail_cons, List.headD_cons, firstFrame_delimit, afterFrame_delimit,
    decode_list_delimit, hp, hv, Option.bind_some, Option.map_some, Option.isSome_some,
    hne, Bool.not_false, Bool.true_and, bool_eq_of_decode hb, ite_true, frameLt_decode hx,
    he, decide_eq_true e.isLt, hsel, hval, Bool.and_eq_true, fresh_iff hv]

private theorem row_leaf {p : Bits} {j : ℕ} (hp : bitDecode p = some (false, j))
    (x s : Bits) (c a : Bool) (table : Bits) :
    row x s c table (a :: (delimit p ++ [])) = true ↔
      j < 2 ∧ (a = true → decide (0 < j) = c) := by
  obtain ⟨hb, hj⟩ := decode_pair_fields hp
  have he : decodeNat (afterFrame p) = j := Option.some.inj hj
  have hn : bitDecode (α := List Tok) [] = some [] := rfl
  have hne : (delimit p ++ []).isEmpty = false := by cases p <;> rfl
  cases a <;> simp only [row, List.tail_cons, List.headD_cons, firstFrame_delimit,
    afterFrame_delimit, decode_list_delimit, hp, hn, Option.bind_some, Option.map_some,
    Option.isSome_some, hne, Bool.not_false, Bool.true_and, bool_eq_of_decode hb,
    Bool.false_eq_true, ite_false, he, show decodeNat [false] = 2 from rfl,
    show decodeNat [] = 0 from rfl] <;> simp

private theorem rows_sound {x s table bs : Bits} {js : List ℕ} {c : Bool} {rs : List Bits}
    (hx : bitDecode x = some bs) (hs : bitDecode s = some js)
    (ht : undelimitBlocks table = some rs) (ok : ∀ r ∈ rs, row x s c table r = true)
    (q : Bits) (hq : q ∈ rs) (fuel : ℕ) (hf : q.tail.length < fuel) :
    ∃ t : Tree bs.length, bitDecode q.tail = some (tokens t) ∧ IsFree t ∧
      Walk (selected bs.length js) bs.get c (q.headD false) t := by
  induction fuel generalizing q with
  | zero => omega
  | succ fuel ih =>
    have h := ok q hq
    obtain ⟨hd, hn⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    obtain ⟨ts, hd⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨p, v, ⟨b, j⟩, rest, hu, rfl, hp, hv⟩ := uncons hd (by
      intro he; simp [he] at hn)
    cases q with
    | nil => simp at hn
    | cons a u =>
      change u = _ at hu
      subst u
      simp only [List.headD_cons, List.tail_cons] at hf ⊢
      have hh := (Bool.and_eq_true_iff.mp h).2
      obtain ⟨hb, hj⟩ := decode_pair_fields hp
      simp only [List.tail_cons, firstFrame_delimit, afterFrame_delimit, bool_eq_of_decode hb,
        List.headD_cons] at hh
      cases b with
      | false =>
        have he : v = [] := by simpa using (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp hh).1).1
        subst v
        obtain ⟨hj, ha⟩ := (row_leaf hp x s c a table).mp h
        refine ⟨.leaf (decide (0 < j)), ?_, trivial, ha⟩
        have ej : (decide (0 < j)).toNat = j := by interval_cases j <;> rfl
        rw [tokens, ej, decode_list_delimit, hp]
        rfl
      | true =>
        have hj' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1
        rw [frameLt_decode hx, (Option.some.inj hj : decodeNat (afterFrame p) = j),
          decide_eq_true_eq] at hj'
        let e : Fin bs.length := ⟨j, hj'⟩
        obtain ⟨hfree, hchildren⟩ := (row_node (e := e) hx hs hp hv).mp h
        obtain ⟨l, hl, r, hr, al, ar, hcat⟩ := (children_iff ht).mp hchildren
        rw [← hcat, List.length_append, length_delimit, List.length_append] at hf
        obtain ⟨lt, dl, fl, wl⟩ := ih l hl (by omega)
        obtain ⟨rt, dr, fr, wr⟩ := ih r hr (by omega)
        have hv' := decode_append dl dr
        rw [hcat] at hv'
        have er := Option.some.inj (hv.symm.trans hv')
        rw [er, List.mem_append, not_or] at hfree
        rw [al] at wl
        rw [ar] at wr
        refine ⟨.node e lt rt, ?_, ?_, ?_⟩
        · rw [tokens, decode_list_delimit, hp, hv']
          rfl
        · rw [IsFree, mem_features, mem_features]
          exact ⟨hfree.1, hfree.2, fl, fr⟩
        · rw [Walk]
          exact ⟨wl, wr⟩

-- The trace remains valid in any larger table. This lets the two subtrees build their
-- rows independently before the parent combines them.
private theorem make_rows {x s bs u : Bits} {js : List ℕ} {c a : Bool}
    (hx : bitDecode x = some bs) (hs : bitDecode s = some js) (t : Tree bs.length)
    (hd : bitDecode u = some (tokens t)) (hf : IsFree t)
    (hw : Walk (selected bs.length js) bs.get c a t) :
    ∃ rs : List Bits, (a :: u) ∈ rs ∧ rs.length = (tokens t).length ∧
      (∀ q ∈ rs, q.length ≤ u.length + 1) ∧
      ∀ table big, undelimitBlocks table = some big → rs ⊆ big →
        ∀ q ∈ rs, row x s c table q = true := by
  induction t generalizing u a with
  | leaf b =>
    obtain ⟨p, v, _, _, rfl, he, hp, hv⟩ := uncons hd (by rintro rfl; cases hd)
    rw [tokens] at he
    cases he
    obtain rfl := decode_nil hv
    refine ⟨[a :: (delimit p ++ [])], by simp, rfl, by simp, ?_⟩
    intro table big _ _ q hq
    obtain rfl := List.mem_singleton.mp hq
    rw [row_leaf hp]
    cases b <;> exact ⟨by decide, hw⟩
  | node e l r il ir =>
    obtain ⟨p, v, _, _, rfl, he, hp, hv⟩ := uncons hd (by rintro rfl; cases hd)
    rw [tokens] at he
    cases he
    obtain ⟨vl, vr, rfl, dl, dr⟩ := decode_split hv
    rw [IsFree] at hf
    rw [Walk] at hw
    obtain ⟨ls, ml, nl, bl, ol⟩ := il dl hf.2.2.1 hw.1
    obtain ⟨rs, mr, nr, br, or'⟩ := ir dr hf.2.2.2 hw.2
    refine ⟨(a :: (delimit p ++ (vl ++ vr))) :: (ls ++ rs), List.mem_cons_self, ?_, ?_, ?_⟩
    · simp [tokens, nl, nr]
    · intro q hq
      simp only [List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | hl | hr
      · exact le_rfl
      · simp only [List.length_append]; have := bl q hl; omega
      · simp only [List.length_append]; have := br q hr; omega
    · intro table big ht sub q hq
      have sl : ls ⊆ big := fun _ h => sub (List.mem_cons_of_mem _ (List.mem_append_left _ h))
      have sr : rs ⊆ big := fun _ h => sub (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      simp only [List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | hl | hr
      · rw [row_node hx hs hp hv, children_iff ht]
        refine ⟨?_, _, sl ml, _, sr mr, rfl, rfl, rfl⟩
        rw [List.mem_append, not_or, ← mem_features, ← mem_features]
        exact ⟨hf.1, hf.2.1⟩
      · exact ol table big ht sl q hl
      · exact or' table big ht sr q hr

/-! ### Checking the certificate on bitstrings -/

private def rowWith (ctx r : Bits) : Bool :=
  let w := afterFrame ctx
  row (firstFrame ctx) (firstFrame w) ((afterFrame w).headD false) (afterFrame w).tail r

private def verify (q : Bits × Bits) : Bool :=
  let u := firstFrame q.1
  let x := firstFrame (afterFrame q.1)
  let k := afterFrame (afterFrame q.1)
  let s := firstFrame q.2
  let table := (afterFrame q.2).tail
  (bitDecode (α := MinimumSufficientReasonDecisionTreesInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) s).isSome && !frameLt k s &&
    anyF (fun target r => decide (target = r)) (true :: u) table &&
    allF rowWith (delimit x ++ q.2) table

private theorem verify_iff {z w bs : Bits} {ts : List Tok} {k : ℕ} {js : List ℕ}
    (hz : bitDecode z = some (ts, bs, k)) (hs : bitDecode (firstFrame w) = some js) :
    verify (z, w) = true ↔ js.length ≤ k ∧ ∃ rs,
      undelimitBlocks (afterFrame w).tail = some rs ∧ (true :: firstFrame z) ∈ rs ∧
      ∀ q ∈ rs, row (firstFrame (afterFrame z)) (firstFrame w) ((afterFrame w).headD false)
        (afterFrame w).tail q = true := by
  have hk : decodeNat (afterFrame (afterFrame z)) = k :=
    Option.some.inj (decode_pair_fields (decode_pair_fields hz).2).2
  cases ht : undelimitBlocks (afterFrame w).tail <;>
    simp [verify, hz, hs, frameLt_decode hs, hk, anyF, allF, ht, rowWith, and_assoc]

private theorem sound {z w bs : Bits} {ts : List Tok} {k : ℕ}
    (hz : bitDecode z = some (ts, bs, k)) (h : verify (z, w) = true) :
    WellFormed (ts, bs, k) ∧ MinimumSufficientReasonDecisionTreesFeasible (ts, bs, k) := by
  cases hs : bitDecode (α := List ℕ) (firstFrame w) with
  | none => simp [verify, hs] at h
  | some js =>
    obtain ⟨hk, rs, ht, hr, ok⟩ := (verify_iff hz hs).mp h
    obtain ⟨hu, hrest⟩ := decode_pair_fields hz
    obtain ⟨t, hd, hf, hw⟩ := rows_sound (decode_pair_fields hrest).1 hs ht ok _ hr
      ((firstFrame z).length + 1) (Nat.lt_succ_self _)
    have et := Option.some.inj (hu.symm.trans hd)
    subst ts
    have hp := parse_tokens t [] (tokens t).length le_rfl
    rw [List.append_nil] at hp
    have he : tree (tokens t, bs, k) = t := by simp [tree, numFeatures, hp]
    refine ⟨⟨?_, he.symm ▸ hf⟩, selected bs.length js, ?_, ?_⟩
    · simp [numFeatures, hp]
    · let s := selected bs.length js
      have sub : s.image Fin.val ⊆ js.toFinset := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
      rw [← Finset.card_image_of_injective s Fin.val_injective]
      exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans hk)
    · have hc := (walk_iff _ _ _ _ t hf).mp hw rfl
      intro y hy
      rw [he]
      exact (hc y hy).trans (hc bs.get (fun _ _ => rfl)).symm

private theorem trace_length (rs : List Bits) (bound : ℕ) (h : ∀ q ∈ rs, q.length ≤ bound + 1) :
    (rs.map delimit).flatten.length ≤ rs.length * (2 * bound + 3) := by
  induction rs with
  | nil => simp
  | cons q rs ih =>
    have := h q List.mem_cons_self
    specialize ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    rw [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons, Nat.succ_mul rs.length]
    omega

private theorem complete {z bs : Bits} {ts : List Tok} {k : ℕ}
    (hz : bitDecode z = some (ts, bs, k)) (hf : WellFormed (ts, bs, k))
    (hy : MinimumSufficientReasonDecisionTreesFeasible (ts, bs, k)) :
    ∃ w : Bits, w.length ≤ 2 * (z.length * (2 * z.length + 1)) + 2 +
      z.length * (2 * z.length + 3) ∧ verify (z, w) = true := by
  obtain ⟨s, hk, hy⟩ := hy
  let js := (s.sort).map Fin.val
  have hlen : js.length = s.card := by simp [js]
  have hsel : selected bs.length js = s := by
    ext i
    simp [selected, js, Fin.val_inj]
  have hn := decoded_middle_list_length_le hz
  have hj : js.length ≤ z.length := hlen.le.trans ((Finset.card_le_univ s).trans (by
    simpa [numFeatures] using hn))
  have hjb := bounded_nat_list_encode_length_le js z.length hj (by
    intro j hj'
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hj'
    exact e.isLt.trans_le hn)
  obtain ⟨u, rest, he, hu, hrest⟩ := decoded_pair_parts hz
  have hul : u.length ≤ z.length := by rw [he, List.length_append, length_delimit]; omega
  have heu : firstFrame z = u := by rw [he, firstFrame_delimit]
  have hx := (decode_pair_fields (decode_pair_fields hz).2).1
  let t := tree (ts, bs, k)
  have hp : parse bs.length ts.length ts = some (t, []) := by
    obtain ⟨hp, _⟩ := hf
    obtain ⟨⟨t', r⟩, hd, hr⟩ := Option.map_eq_some_iff.mp hp
    change r = [] at hr
    subst r
    simp only [numFeatures] at hd
    simp [t, tree, numFeatures, hd]
  have et : ts = tokens t := by simpa using tokens_of_parse hp
  have hd : bitDecode u = some (tokens t) := hu.trans (congrArg some et)
  let c := t.eval bs.get
  have hw : Walk (selected bs.length js) bs.get c true t := by
    rw [hsel, walk_iff _ _ _ _ _ hf.2]
    exact fun _ => hy
  obtain ⟨rs, hr, hl, hb, ok⟩ := make_rows hx (bitDecode_bitEncode js) t hd hf.2 hw
  let table := (rs.map delimit).flatten
  have ht : undelimitBlocks table = some rs := undelimitBlocks_flatten_delimit _
  refine ⟨delimit (bitEncode js) ++ c :: table, ?_, ?_⟩
  · have hrl : rs.length ≤ z.length := by rw [hl, ← et]; exact decoded_fst_list_length_le hz
    have htb : table.length ≤ z.length * (2 * z.length + 3) :=
      (trace_length rs u.length hb).trans (Nat.mul_le_mul hrl (by omega))
    rw [List.length_append, length_delimit, List.length_cons]
    omega
  · rw [verify_iff (js := js) hz (by rw [firstFrame_delimit, bitDecode_bitEncode])]
    simp only [firstFrame_delimit, afterFrame_delimit, List.headD_cons, List.tail_cons, heu]
    exact ⟨hlen.le.trans hk, rs, ht, hr, ok table rs ht (by exact fun _ h => h)⟩

/-! ### Polynomial time on arbitrary inputs -/

-- A final high bit makes binary decoding injective, including on the empty word.
private theorem polySegmentEq {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun z => decide (u z = v z) := by
  have recover (p : Bits) : encodeNat (decodeNat (p ++ [true])) = p ++ [true] := by
    rw [← normalizeNat_eq_encode_decode]
    simp [normalizeNat]
  have inj : Function.Injective (fun p : Bits => decodeNat (p ++ [true])) := by
    intro p q h
    simpa only [recover, List.append_cancel_right_eq] using congrArg encodeNat h
  convert polyNatEq (polyAppend hu (polyConst [true])) (polyAppend hv (polyConst [true])) using 2
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact inj.eq_iff.symm

private theorem polyConsBit {a : Bits → Bool} {u : Bits → Bits} (ha : IsPolyTime a)
    (hu : IsPolyTime u) : IsPolyTime fun z => a z :: u z :=
  polyAppend (ha.comp isPolyTime_singleton) hu

private theorem polyChildren {t v : Bits → Bits} {a b : Bits → Bool}
    (ht : IsPolyTime t) (ha : IsPolyTime a) (hb : IsPolyTime b) (hv : IsPolyTime v) :
    IsPolyTime fun z => children (t z) (a z) (b z) (v z) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have l := f.comp f
  have j : IsPolyTime fun z => joinTest (firstFrame z) (afterFrame z) :=
    polySegmentEq (polyConsBit (polyHead l) (polyConsBit (polyHead g)
      (polyAppend (l.comp polyTail) (g.comp polyTail)))) (f.comp g)
  have r : IsPolyTime fun z => findRight (firstFrame z) (afterFrame z) :=
    polyAnyF j (polyPack g (f.comp g)) l
  exact polyAnyF r (polyPack ht (polyConsBit ha (polyConsBit hb hv))) ht

private theorem polyRow : IsPolyTime fun z => rowWith (firstFrame z) (afterFrame z) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have x := f.comp f
  have w := f.comp g
  have s := w.comp f
  have c := polyHead (w.comp g)
  have table := (w.comp g).comp polyTail
  have a := polyHead g
  have u := g.comp polyTail
  have p := u.comp f
  have v := u.comp g
  have j := p.comp g
  have valid := combine Bool.and
    (polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_nat) _ u)
    (polyNotB (u.comp polyIsEmpty))
  have freshCheck : IsPolyTime fun z => fresh (afterFrame (firstFrame (afterFrame z).tail))
      (afterFrame (afterFrame z).tail) :=
    polyAllF (P := fun e t => !((firstFrame t).headD false &&
      decide (decodeNat (afterFrame t) = decodeNat e)))
      (polyNotB (combine Bool.and (polyHead (g.comp f)) (polyNatEq (g.comp g) f))) j v
  have fixed := polyNatMemRaw s j
  have value := polyHead (polyFrameAt j x)
  have active (b : Bool) := combine Bool.and a (combine Bool.or (polyNotB fixed)
    (combine (fun y _ => y == b) value value))
  have node := combine Bool.and (combine Bool.and (polyFrameLt j x) freshCheck)
    (polyChildren table (active true) (active false) v)
  have leaf := combine Bool.and
    (combine Bool.and (v.comp polyIsEmpty) (polyNatLt j (polyConst [false])))
    (combine Bool.or (polyNotB a) (combine (· == ·) (polyNatLt (polyConst []) j) c))
  exact combine Bool.and valid (polyIteB (polyHead (p.comp f)) node leaf)

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have un : IsPolyTime unframeBits := polyBlocks _ _ _
  have z := f.comp un
  have w := g.comp un
  have inst : PolyDecodable MinimumSufficientReasonDecisionTreesInstance :=
    polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_nat)
  have js := w.comp f
  have table := (w.comp g).comp polyTail
  have valid := combine Bool.and (inst _ z) (polyDecodable_list polyDecodable_nat _ js)
  have budget := polyNotB (polyFrameLt ((z.comp g).comp g) js)
  have root := polyAnyF (P := fun target r => decide (target = r)) (polySegmentEq f g)
    (polyAppend (polyConst [true]) (z.comp f)) table
  have rows := polyAllF polyRow (polyPack ((z.comp g).comp f) w) table
  refine polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and valid budget) root)
    rows) fun ⟨p, t⟩ => ?_
  have pair : bitEncode (p, t) = delimit (bitEncode p) ++ bitEncode t := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, List.singleton_append]

/-- **MINIMUM SUFFICIENT REASON for decision trees belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumSufficientReasonDecisionTrees_mem_NP :
    minimumSufficientReasonDecisionTreesDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨C 2 * (X * (C 2 * X + 1)) + C 2 + X * (C 2 * X + C 3), verify, polyVerify,
      fun z => ?_⟩
  cases hz : bitDecode (α := MinimumSufficientReasonDecisionTreesInstance) z with
  | none => simp [minimumSufficientReasonDecisionTreesDec, hz, verify]
  | some i =>
    obtain ⟨ts, bs, k⟩ := i
    simp only [minimumSufficientReasonDecisionTreesDec, hz, decide_eq_true_eq]
    constructor
    · rintro ⟨hf, hy⟩
      obtain ⟨w, hw, hv⟩ := complete hz hf hy
      exact ⟨w, by simpa using hw, hv⟩
    · rintro ⟨w, -, hv⟩
      exact sound hz hv

end MetaMathlibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTrees
