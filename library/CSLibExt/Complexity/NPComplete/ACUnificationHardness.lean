/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ACUnificationDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to AC-unification

For each edge `uv` of a three-colouring instance, use a fresh variable `w` and impose
`(u + v) + w = (red + green) + blue`, where only `+` is AC. An ordered binary constructor
joins all these equations into one. To read a colouring from an arbitrary unifier, interpret
terms by lists of nonzero colour counts, with pointwise addition at the AC symbol.

The graph-colouring transducer already allocates three fresh indices per edge and writes
binary labels. We extract the endpoints and the first fresh index from each six-edge block.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ACUnification

open FirstOrder FirstOrder.Language
open UnificationForFinitelyPresentedAlgebras (lang tokens)
open ACMatching (ACEquiv)
open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory

private abbrev Edge := ℕ × ℕ
private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Color := Fin 3
private abbrev arities : List ℕ := [0, 0, 0, 2, 2]
private abbrev T := (lang arities).Term

private def atom {α : Type} (k : Color) : T α :=
  .func (l := 0) ⟨⟨k.val, by change k.val < 5; omega⟩, by fin_cases k <;> rfl⟩ Fin.elim0

private def plus : (lang arities).Functions 2 := ⟨3, rfl⟩
private def link : (lang arities).Functions 2 := ⟨4, rfl⟩

private def total {α : Type} (a b c : T α) := plus.apply₂ (plus.apply₂ a b) c

private def triples : ℕ → List Edge → List Triple
  | _, [] => []
  | w, (u, v) :: es => (u, v, w) :: triples (w + 3) es

private def tree {α : Type} (lhs : Bool) (x : ℕ → T α) : List Triple → T α
  | [] => atom 0
  | (u, v, w) :: ts => link.apply₂
      (if lhs then total (x u) (x v) (x w) else total (atom 0) (atom 1) (atom 2))
      (tree lhs x ts)

private theorem subst_apply {α : Type} (σ : α → T ℕ) (f : (lang arities).Functions 2)
    (a b : T α) : (f.apply₂ a b).subst σ = f.apply₂ (a.subst σ) (b.subst σ) := by
  simp only [Functions.apply₂, Term.subst]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem subst_atom {α : Type} (σ : α → T ℕ) (k : Color) :
    (atom k).subst σ = atom k := by
  simp only [atom, Term.subst]
  congr 1
  funext i
  exact Fin.elim0 i

private theorem subst_tree {α : Type} (σ : α → T ℕ) (lhs : Bool) (x : ℕ → T α)
    (ts : List Triple) : (tree lhs x ts).subst σ = tree lhs (fun i => (x i).subst σ) ts := by
  induction ts with
  | nil => exact subst_atom σ 0
  | cons t ts ih =>
    rcases t with ⟨u, v, w⟩
    cases lhs <;> simp only [tree, total, Bool.false_eq_true, ↓reduceIte, subst_apply,
      subst_atom, ih]

/-! ### Reading a colouring from a unifier -/

private abbrev Weight := {p : Color → ℕ // ∃ i, 0 < p i}

private def unitWeight (k : Color) : Weight := ⟨fun i => if i = k then 1 else 0, k, by simp⟩

private def addWeight (a b : Weight) : Weight :=
  ⟨fun i => a.val i + b.val i, by
    obtain ⟨i, hi⟩ := a.property
    exact ⟨i, Nat.add_pos_left hi _⟩⟩

private def top (l : List Weight) := l.headD (unitWeight 0)

private def value : T ℕ → List Weight
  | .var _ => [unitWeight 0]
  | @Term.func _ _ l f a =>
    if h : 2 = l then
      let p := value (a (Fin.cast h 0))
      let q := value (a (Fin.cast h 1))
      if f.1.val = 3 then [addWeight (top p) (top q)] else top p :: q
    else [unitWeight ⟨f.1.val % 3, Nat.mod_lt _ (by decide)⟩]

private theorem value_plus (a b : T ℕ) :
    value (plus.apply₂ a b) = [addWeight (top (value a)) (top (value b))] := by
  rw [Functions.apply₂, value]
  rfl

private theorem value_link (a b : T ℕ) :
    value (link.apply₂ a b) = top (value a) :: value b := by
  rw [Functions.apply₂, value]
  rfl

private theorem value_respects {s t : T ℕ} (h : ACEquiv [3] s t) : value s = value t := by
  apply h (fun a b => value a = value b)
    ⟨fun _ => rfl, fun he => he.symm, fun h₁ h₂ => h₁.trans h₂⟩
  · intro l f a b hab
    rw [value, value]
    split <;> simp only [hab]
  · intro f hf a b c
    have he : f = plus := Subtype.ext (Fin.ext (List.mem_singleton.mp hf))
    subst f
    simp only [value_plus, top, List.headD_cons, List.cons.injEq, and_true]
    exact Subtype.ext (funext fun i => (Nat.add_assoc _ _ _).symm)
  · intro f hf a b
    have he : f = plus := Subtype.ext (Fin.ext (List.mem_singleton.mp hf))
    subst f
    simp only [value_plus, List.cons.injEq, and_true]
    exact Subtype.ext (funext fun i => Nat.add_comm _ _)

private noncomputable def colour (t : T ℕ) : Color := (top (value t)).property.choose

private theorem proper {x : ℕ → T ℕ} {ts : List Triple}
    (h : value (tree true x ts) = value (tree false x ts)) :
    ∀ t ∈ ts, colour (x t.1) ≠ colour (x t.2.1) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rcases t with ⟨u, v, w⟩
    simp only [tree, Bool.false_eq_true, ↓reduceIte, value_link, List.cons.injEq] at h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · intro he
      have hu : 0 < (top (value (x u))).val (colour (x u)) :=
        (top (value (x u))).property.choose_spec
      have hv : 0 < (top (value (x v))).val (colour (x u)) := by
        rw [show colour (x u) = colour (x v) from he]
        exact (top (value (x v))).property.choose_spec
      have one (i : Color) :
          (top (value (total (atom 0) (atom 1) (atom 2)))).val i = 1 := by
        fin_cases i <;> rfl
      have hw := one (colour (x u))
      rw [← h.1, total, value_plus, value_plus] at hw
      simp only [top, List.headD_cons, addWeight] at hw hu hv
      omega
    · exact ih h.2 t ht

/-! ### Extending a colouring to a unifier -/

private def Rainbow (a b c : T ℕ) := ACEquiv [3] (total a b c) (total (atom 0) (atom 1) (atom 2))

private theorem third (a b : Color) (hne : a ≠ b) : ∃ k, Rainbow (atom a) (atom b) (atom k) := by
  have rotate {x y z} (h : Rainbow x y z) : Rainbow z x y := by
    intro R eq cg assoc comm
    exact eq.trans (eq.symm (eq.trans (comm plus (by simp [plus]) (plus.apply₂ x y) z)
      (assoc plus (by simp [plus]) z x y))) (h R eq cg assoc comm)
  have swap {x y z} (h : Rainbow x y z) : Rainbow y x z := by
    intro R eq cg assoc comm
    refine eq.trans (cg plus ![plus.apply₂ y x, z] ![plus.apply₂ x y, z] ?_)
      (h R eq cg assoc comm)
    intro i
    fin_cases i
    · exact comm plus (by simp [plus]) y x
    · exact eq.refl z
  have h : Rainbow (atom 0) (atom 1) (atom 2) := fun _ eq _ _ _ => eq.refl _
  fin_cases a <;> fin_cases b
  · exact (hne rfl).elim
  · exact ⟨2, h⟩
  · exact ⟨1, swap (rotate h)⟩
  · exact ⟨2, swap h⟩
  · exact (hne rfl).elim
  · exact ⟨0, rotate (rotate h)⟩
  · exact ⟨1, rotate h⟩
  · exact ⟨0, swap (rotate (rotate h))⟩
  · exact (hne rfl).elim

private theorem extend {w : ℕ} {es : List Edge} {f : ℕ → Color}
    (hb : ∀ e ∈ es, e.1 < w ∧ e.2 < w) (hf : ColProper f es) :
    ∃ g : ℕ → T ℕ, (∀ i < w, g i = atom (f i)) ∧
      ∀ t ∈ triples w es, Rainbow (g t.1) (g t.2.1) (g t.2.2) := by
  induction es generalizing w f with
  | nil => exact ⟨fun i => atom (f i), fun _ _ => rfl, by simp [triples]⟩
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    obtain ⟨hu, hv⟩ := hb (u, v) (by simp)
    obtain ⟨k, hk⟩ := third (f u) (f v) (hf (u, v) (by simp))
    let f' := Function.update f w k
    have old {i} (hi : i < w) : f' i = f i := Function.update_of_ne hi.ne _ _
    have bound (e : Edge) (he : e ∈ es) := hb e (List.mem_cons_of_mem _ he)
    obtain ⟨g, hg, htail⟩ := ih (w := w + 3) (f := f') (fun e he => by
      have := bound e he
      omega) (fun e he => by
        rw [old (bound e he).1, old (bound e he).2]
        exact hf e (List.mem_cons_of_mem _ he))
    have agree (i) (hi : i < w) : g i = atom (f i) := by rw [hg i (by omega), old hi]
    refine ⟨g, agree, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · change Rainbow (g u) (g v) (g w)
      rw [agree u hu, agree v hv, hg w (by omega), show f' w = k from Function.update_self ..]
      exact hk
    · exact htail t ht

private theorem unify {x : ℕ → T ℕ} {ts : List Triple}
    (hx : ∀ t ∈ ts, Rainbow (x t.1) (x t.2.1) (x t.2.2)) :
    ACEquiv [3] (tree true x ts) (tree false x ts) := by
  intro R eq cg assoc comm
  induction ts with
  | nil => exact eq.refl _
  | cons t ts ih =>
    rcases t with ⟨u, v, w⟩
    simp only [tree, Bool.false_eq_true, ↓reduceIte, Functions.apply₂]
    apply cg
    intro i
    fin_cases i
    · exact hx (u, v, w) (by simp) R eq cg assoc comm
    · exact ih (fun t ht => hx t (List.mem_cons_of_mem _ ht))

private theorem bounds {w : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < w ∧ e.2 < w) :
    ∀ t ∈ triples w es, t.1 < w + 3 * es.length ∧ t.2.1 < w + 3 * es.length ∧
      t.2.2 < w + 3 * es.length := by
  induction es generalizing w with
  | nil => simp [triples]
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    intro t ht
    simp only [List.length_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · have h := hb (u, v) (by simp)
      dsimp only at h ⊢
      omega
    · have := ih (w := w + 3) (fun a ha => by
        have := hb a (List.mem_cons_of_mem _ ha)
        omega) t ht
      omega

private def variableAt (m i : ℕ) : T (Fin m) :=
  if h : i < m then .var ⟨i, h⟩ else atom 0

private def instanceOf (m : ℕ) (ts : List Triple) : ACUnificationInstance :=
  (arities, [3], m, tokens Fin.val (tree true (variableAt m) ts),
    tokens Fin.val (tree false (variableAt m) ts))

-- The index of a symbol also determines its arity, so dropping the arity loses no information.
private theorem tokens_injective (m : ℕ) :
    Function.Injective (tokens (ar := arities) (α := Fin m) Fin.val) := by
  have inj : Function.Injective (Sum.elim (fun a : Fin m => (0, a.val))
      (fun s : Σ l, (lang arities).Functions l => (1, s.2.1.val))) := by
    rintro (a | ⟨l, i, hi⟩) (b | ⟨k, j, hj⟩) h <;> simp only [Sum.elim_inl, Sum.elim_inr,
      Prod.mk.injEq, true_and] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · obtain rfl := Fin.ext h
      obtain rfl := hi.symm.trans hj
      rfl
  intro s t h
  exact Term.listEncode_injective ((List.map_injective_iff.mpr inj) h)

private theorem correct {n : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    acUnificationDec (bitEncode (instanceOf (n + 3 * es.length) (triples n es))) = true ↔
      ∃ f, ColProper f es := by
  let m := n + 3 * es.length
  let ts := triples n es
  have hw : WellFormed (instanceOf m ts) :=
    ⟨by simp [instanceOf, arities], ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  simp only [acUnificationDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right hw]
  change ACUnificationFeasible (instanceOf m ts) ↔ _
  simp only [ACUnificationFeasible, instanceOf, (tokens_injective m).eq_iff, exists_and_left,
    exists_eq_left, subst_tree]
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨fun i => colour ((variableAt m i).subst σ), fun e he => ?_⟩
    have ends (w : ℕ) (l : List Edge) : (triples w l).map (fun t => (t.1, t.2.1)) = l := by
      induction l generalizing w with
      | nil => rfl
      | cons a l ih => simp [triples, ih]
    rw [← ends n es] at he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    exact proper (value_respects h) t ht
  · rintro ⟨f, hf⟩
    obtain ⟨g, _, hg⟩ := extend hb hf
    let σ : Fin m → T ℕ := fun i => g i.val
    refine ⟨σ, unify ?_⟩
    intro t ht
    obtain ⟨hu, hv, hw⟩ := bounds hb t ht
    have app (i : ℕ) (hi : i < m) : (variableAt m i).subst σ = g i := by
      simp [variableAt, hi, σ]
    rw [app _ hu, app _ hv, app _ hw]
    exact hg t ht

/-! ### Computing the token streams -/

open GraphColoring.Hardness (gad gadget convF_encodeE reduceCol_range)
open GraphColoring.Transducer (convF isPolyTime_convF)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

private def chunk (lhs : Bool) (t : Triple) : Bits :=
  if lhs then bitEncode ([(1, 4), (1, 3), (1, 3), (0, t.1), (0, t.2.1), (0, t.2.2)] : List Edge)
  else bitEncode ([(1, 4), (1, 3), (1, 3), (1, 0), (1, 1), (1, 2)] : List Edge)

private def stop : Bits := bitEncode ([(1, 0)] : List Edge)

private theorem tokens_apply {m : ℕ} (f : (lang arities).Functions 2) (a b : T (Fin m)) :
    tokens Fin.val (f.apply₂ a b) = (1, f.1.val) :: (tokens Fin.val a ++ tokens Fin.val b) := by
  simp only [tokens, Functions.apply₂, Term.listEncode, show List.finRange 2 = [0, 1] by rfl,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_append]
  rfl

private theorem encode_tree {m : ℕ} {ts : List Triple} (lhs : Bool)
    (hb : ∀ t ∈ ts, t.1 < m ∧ t.2.1 < m ∧ t.2.2 < m) :
    bitEncode (tokens Fin.val (tree lhs (variableAt m) ts)) = ts.flatMap (chunk lhs) ++ stop := by
  have sym (k : Color) : tokens Fin.val (atom k : T (Fin m)) = [(1, k.val)] := rfl
  have var (i : ℕ) (hi : i < m) : tokens Fin.val (variableAt m i) = [(0, i)] := by
    rw [variableAt, dite_eq_left hi]
    rfl
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨u, v, w⟩
    obtain ⟨hu, hv, hw⟩ := hb (u, v, w) (by simp)
    have tailEq := ih (fun t ht => hb t (List.mem_cons_of_mem _ ht))
    cases lhs <;> simp only [tree, Bool.false_eq_true, ↓reduceIte, total, tokens_apply,
      var u hu, var v hv, var w hw, sym, List.cons_append, List.nil_append, bitEncode_cons,
      tailEq, List.flatMap_cons, chunk, show bitEncode ([] : List Edge) = [] by rfl,
      List.append_assoc] <;> rfl

-- The first of the six pairs is (u,w) and the last is (w+2,v). Each endpoint code
-- becomes the second field of a variable token; the code of its first field, zero, is empty.
private def lastPair (s : Bits) : Bits :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))

private def header := bitEncode ([(1, 4), (1, 3), (1, 3)] : List Edge)

private def emit (lhs : Bool) (s : Bits) : Bits :=
  if lhs then
    header ++ (delimit (false :: firstFrame (firstFrame s)) ++
      (delimit (false :: afterFrame (firstFrame (lastPair s))) ++
        delimit (false :: afterFrame (firstFrame s))))
  else chunk false (0, 0, 0)

private def step (lhs : Bool) (s : Bits) : Bits :=
  let xs := firstFrame s
  if xs.isEmpty then s
  else delimit (afterFrame (lastPair xs)) ++ (afterFrame s ++ emit lhs xs)

private theorem polyStep (lhs : Bool) : IsPolyTime (step lhs) := by
  have p := polyAfterFrame
  have q : IsPolyTime lastPair := (((p.comp p).comp p).comp p).comp p
  have variableBits {g : Bits → Bits} (hg : IsPolyTime g) :
      IsPolyTime (fun s => delimit (false :: g s)) :=
    (polyAppend (polyConst [false]) hg).comp polyDelimit
  have he : IsPolyTime (emit lhs) := by
    cases lhs
    · exact polyConst _
    · exact polyAppend (polyConst header) (polyAppend (variableBits
        (polyFirstFrame.comp polyFirstFrame)) (polyAppend (variableBits
          ((q.comp polyFirstFrame).comp p)) (variableBits (polyFirstFrame.comp p))))
  have hId : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  exact polyIte (polyFirstFrame.comp polyIsEmpty) hId
    (polyPack ((polyFirstFrame.comp q).comp p) (polyAppend p (polyFirstFrame.comp he)))

-- Even for malformed input, the three variable fields are paid for by disjoint parts
-- of the consumed frames. Only the fixed tokens and framing bits add to the length.
private theorem step_length (lhs : Bool) (s : Bits) :
    (bitEncode (step lhs s)).length ≤ (bitEncode s).length + 600 := by
  have h (x : Bits) : (afterFrame (lastPair x)).length + (emit lhs x).length ≤ x.length + 99 := by
    have h₁ := length_frames x
    have h₂ := length_frames (firstFrame x)
    have h₃ : (lastPair x).length ≤ (afterFrame x).length :=
      (length_afterFrame_le _).trans ((length_afterFrame_le _).trans
        ((length_afterFrame_le _).trans (length_afterFrame_le _)))
    have h₄ := length_frames (lastPair x)
    have h₅ := length_afterFrame_le (firstFrame (lastPair x))
    have hh : header.length ≤ 50 := by decide
    have hc : (chunk false (0, 0, 0)).length ≤ 99 := by decide
    unfold emit
    split
    · simp only [List.length_append, length_delimit, List.length_cons]
      omega
    · omega
  have := h (firstFrame s)
  have := length_frames s
  simp only [length_bitEncode_bits, step]
  split
  · omega
  · simp only [List.length_append, length_delimit]
    omega

private theorem encode_pair (u v : ℕ) :
    bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl

private theorem run (lhs : Bool) (es : List Edge) (w : ℕ) (acc : Bits) (k : ℕ)
    (hk : (bitEncode (gad w es)).length ≤ k) :
    (step lhs)^[k] (delimit (bitEncode (gad w es)) ++ acc) =
      delimit [] ++ (acc ++ (triples w es).flatMap (chunk lhs)) := by
  induction es generalizing w acc k with
  | nil =>
    simp only [gad, triples, List.flatMap_nil, List.append_nil]
    apply Function.iterate_fixed
    simp [step, show bitEncode ([] : List Edge) = [] by rfl]
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    let xs := bitEncode (gad w ((u, v) :: es))
    have small : (bitEncode (gad (w + 3) es)).length < xs.length := by
      simp only [xs, gad, gadget, List.cons_append, List.nil_append, bitEncode_cons,
        List.length_append, length_delimit]
      omega
    have notEmpty : xs.isEmpty = false := List.isEmpty_eq_false_iff.mpr
      (List.ne_nil_of_length_pos (by omega))
    have skip : afterFrame (lastPair xs) = bitEncode (gad (w + 3) es) := by
      simp only [xs, gad, gadget, List.cons_append, List.nil_append, bitEncode_cons,
        lastPair, afterFrame_delimit]
    have write : emit lhs xs = chunk lhs (u, v, w) := by
      cases lhs
      · rfl
      · simp only [emit, xs, gad, gadget, List.cons_append, List.nil_append, bitEncode_cons,
          lastPair, firstFrame_delimit, afterFrame_delimit, encode_pair, chunk, ↓reduceIte,
          show bitEncode ([] : List Edge) = [] by rfl, List.append_nil]
        rfl
    change xs.length ≤ k at hk
    cases k with
    | zero => omega
    | succ k =>
      change (step lhs)^[k + 1] (delimit xs ++ acc) = _
      rw [Function.iterate_succ_apply]
      simp only [step, firstFrame_delimit, afterFrame_delimit, notEmpty, Bool.false_eq_true,
        ↓reduceIte, skip, write]
      rw [ih _ _ _ (by omega), triples, List.flatMap_cons, List.append_assoc]

private theorem stream (lhs : Bool) : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ w es, f (bitEncode (gad w es)) = (triples w es).flatMap (chunk lhs) ++ stop := by
  have hi := IsPolyTime.iterate (polyStep lhs) 600 (step_length lhs)
  refine ⟨_, polyAppend ((polyDelimit.comp hi).comp polyAfterFrame) (polyConst stop), ?_⟩
  intro w es
  have hk : (bitEncode (gad w es)).length ≤
      (bitEncode (delimit (bitEncode (gad w es)))).length + 1 := by
    rw [length_bitEncode_bits, length_delimit]
    omega
  have hr := run lhs es w [] _ hk
  simp only [List.append_nil, List.nil_append] at hr
  simp only [Function.comp_apply, hr, afterFrame_delimit]

private theorem convertGraph : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ n es, (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      f (encodeE n es) = bitEncode (instanceOf (n + 3 * es.length) (triples n es)) := by
  obtain ⟨left, hl, hle⟩ := stream true
  obtain ⟨right, hr, hre⟩ := stream false
  have pairs := polyAfterFrame.comp polyFirstFrame
  refine ⟨_, isPolyTime_convF.comp (polyPack (polyConst (bitEncode arities))
    (polyPack (polyConst (bitEncode ([3] : List ℕ))) (polyPack polyFirstFrame
      (polyPack (pairs.comp hl) (pairs.comp hr))))), ?_⟩
  intro n es hb
  have fmt : bitEncode (GraphColoring.Hardness.target n es) =
      delimit (bitEncode (n + 3 * es.length)) ++
        (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)) := rfl
  simp only [Function.comp_apply, convF_encodeE, fmt, firstFrame_delimit, afterFrame_delimit,
    hle, hre, ← encode_tree true (bounds hb), ← encode_tree false (bounds hb)]
  rfl

/-- **SAT reduces to AC-UNIFICATION.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Kapur and Narendran (1992); Benanav, Kapur and Narendran
(1987). -/
public theorem satDec_polyManyOneRed_acUnification :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec acUnificationDec := by
  obtain ⟨f, hf, he⟩ := convertGraph
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, he n es hr, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb, correct hr]

end MetaMathlibExt.Complexity.NPComplete.ACUnification
