/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KD45SatisfiabilityDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# KD45 satisfiability belongs to NP

This module proves `kd45Satisfiability_mem_NP`. A formula satisfiable in a KD45 structure holds at
the root of a model in which every world has the same successors, at most one more of them than the
formula has occurrences of the modal operator. A certificate lists the root and these successors,
each as the list of the variable tokens true at it. The verifier evaluates the postfix formula on
this model with a stack of truth columns, one truth value per listed world.

The verifier is composed from the tests on decoded data of
`Cslib.Complexity.PolynomialEncoding.Decoded`. The evaluation is a left fold over the tokens that
is polynomial-time by `Cslib.Complexity.PolynomialEncoding.PolyRaw.foldl`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability

open Cslib.Modal
open MetaMathlibExt.Complexity.NPComplete.ModalLogicS5Satisfiability
  (ModalLogicS5SatisfiabilityInstance WellFormed parse)
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding.Decoded Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Small models -/

private def boxArgs : Formula ℕ → List (Formula ℕ)
  | .atom _ | .bot => []
  | .imp a b => boxArgs a ++ boxArgs b
  | .box a => a :: boxArgs a

private theorem length_boxArgs_parse {ts : List ℕ} {stack : List (Formula ℕ)}
    {φ : Formula ℕ} (hp : parse ts stack = some φ) :
    (boxArgs φ).length ≤ ts.length + (stack.map fun f => (boxArgs f).length).sum := by
  induction ts generalizing stack with
  | nil =>
    cases stack with
    | nil => simp [parse] at hp
    | cons a stack =>
      cases stack with
      | nil => cases hp; simp
      | cons b stack => simp [parse] at hp
  | cons t ts ih =>
    rcases t with _ | _ | _ | t
    · rcases stack with _ | ⟨b, _ | ⟨a, stack⟩⟩
      · simp [parse] at hp
      · simp [parse] at hp
      · have h := ih (stack := Formula.and a b :: stack) hp
        simp [Formula.and, Formula.neg, boxArgs] at h ⊢
        omega
    · rcases stack with _ | ⟨a, stack⟩
      · simp [parse] at hp
      · have h := ih (stack := Formula.neg a :: stack) hp
        simp [Formula.neg, boxArgs] at h ⊢
        omega
    · rcases stack with _ | ⟨a, stack⟩
      · simp [parse] at hp
      · have h := ih (stack := Formula.box a :: stack) hp
        simp [boxArgs] at h ⊢
        omega
    · have h := ih (stack := Formula.atom t :: stack) hp
      simp [boxArgs] at h ⊢
      omega

private def restrictCluster {W : Type} (M : KripkeModel W ℕ) (cluster : List W) :
    KripkeModel W ℕ :=
  ⟨M.nonempty_world, fun _ v => v ∈ cluster, M.valuation⟩

private theorem preserves_on_cluster {W : Type} {M : KripkeModel W ℕ} {root : W}
    {cluster : List W} (hsub : ∀ v ∈ cluster, M.rel root v)
    (heq : ∀ v, v = root ∨ M.rel root v → ∀ u, M.rel v u ↔ M.rel root u)
    {φ : Formula ℕ}
    (hcounter : ∀ a ∈ boxArgs φ, ¬M.Satisfies root (.box a) →
      ∃ v ∈ cluster, ¬M.Satisfies v a)
    (v : W) (hv : v = root ∨ M.rel root v) :
    (restrictCluster M cluster).Satisfies v φ ↔ M.Satisfies v φ := by
  induction φ generalizing v with
  | atom => rfl
  | bot => rfl
  | imp a b ia ib =>
    have ha := ia (fun f hf => hcounter f (List.mem_append_left _ hf)) v hv
    have hb := ib (fun f hf => hcounter f (List.mem_append_right _ hf)) v hv
    simp only [KripkeModel.satisfies_imp, ha, hb]
  | box a ih =>
    have hinner (u : W) (hu : u ∈ cluster) :
        (restrictCluster M cluster).Satisfies u a ↔ M.Satisfies u a :=
      ih (fun f hf => hcounter f (List.mem_cons_of_mem _ hf)) u (Or.inr (hsub u hu))
    constructor
    · intro h
      by_contra hn
      have hnr : ¬M.Satisfies root (.box a) := by
        intro hr
        apply hn
        exact fun u hu => hr u ((heq v hv u).mp hu)
      obtain ⟨u, hu, hnu⟩ := hcounter a (List.mem_cons_self) hnr
      exact hnu ((hinner u hu).mp (h u hu))
    · exact fun h u hu => (hinner u hu).mpr (h u ((heq v hv u).mpr (hsub u hu)))

-- Every relevant false box gets one witness in the root's successor cluster.
private theorem small_cluster {W : Type} {M : KripkeModel W ℕ} {root : W}
    {φ : Formula ℕ} (hs : Relation.Serial M.rel) (ht : IsTrans W M.rel)
    (he : Relation.RightEuclidean M.rel) (hφ : M.Satisfies root φ) :
    ∃ cluster : List W, cluster ≠ [] ∧ cluster.length ≤ (boxArgs φ).length + 1 ∧
      (restrictCluster M cluster).Satisfies root φ := by
  classical
  obtain ⟨initial, hi⟩ := hs.serial root
  have hex (a : Formula ℕ) (h : ¬M.Satisfies root (.box a)) :
      ∃ v, M.rel root v ∧ ¬M.Satisfies v a := by
    simpa only [KripkeModel.satisfies_box, not_forall, not_imp, exists_prop] using h
  let pick (a : Formula ℕ) := if h : ¬M.Satisfies root (.box a) then
    (hex a h).choose else initial
  let cluster := initial :: (boxArgs φ).map pick
  have hsub : ∀ v ∈ cluster, M.rel root v := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    unfold pick
    split
    · rename_i hn
      exact (hex a hn).choose_spec.1
    · exact hi
  have heq (v : W) (hv : v = root ∨ M.rel root v) (u : W) :
      M.rel v u ↔ M.rel root u := by
    rcases hv with rfl | hv
    · rfl
    · exact ⟨fun h => ht.trans _ _ _ hv h, fun h => he.rightEuclidean hv h⟩
  refine ⟨cluster, by simp [cluster], by simp [cluster], ?_⟩
  apply (preserves_on_cluster hsub heq ?_ root (Or.inl rfl)).mpr hφ
  intro a ha hn
  refine ⟨pick a, List.mem_cons_of_mem _ (List.mem_map_of_mem ha), ?_⟩
  change ¬M.Satisfies (if h : ¬M.Satisfies root (.box a) then
    (hex a h).choose else initial) a
  rw [dite_eq_left hn]
  exact (hex a hn).choose_spec.2

/-! ### Evaluation with a stack of truth columns -/

/-- One token of a postfix formula acting on a stack of truth columns, each holding one truth value
per listed world, the root first. A missing operand reads as the empty column. -/
private def evalStep (worlds : List (List ℕ)) (stk : List (List Bool)) (t : ℕ) :
    List (List Bool) :=
  if t = 0 then
    (((stk.drop 1).headD []).zip (stk.headD [])).map (fun p => p.1 && p.2) :: stk.drop 2
  else if t = 1 then (stk.headD []).map (fun b => !b) :: stk.drop 1
  else if t = 2 then
    (stk.headD []).map (fun _ => ((stk.headD []).drop 1).all fun b => b) :: stk.drop 1
  else worlds.map (fun v => decide (t ∈ v)) :: stk

/-- The stack holds a single column, whose value at the root is true. -/
private def accepting (stk : List (List Bool)) : Bool :=
  decide (stk.length = 1) && (stk.headD []).headD false

-- An empty column is never removed: the columns computed from it are empty too.
private theorem accepting_of_nil_mem {worlds : List (List ℕ)} (ts : List ℕ)
    {stk : List (List Bool)} (h : [] ∈ stk) :
    accepting (ts.foldl (evalStep worlds) stk) = false := by
  induction ts generalizing stk with
  | nil =>
    rcases stk with _ | ⟨b, _ | ⟨a, stk⟩⟩ <;> simp_all [accepting]
  | cons t ts ih =>
    refine ih ?_
    unfold evalStep
    rcases stk with _ | ⟨b, _ | ⟨a, stk⟩⟩ <;> split_ifs <;> simp_all
    grind

open Classical in
private noncomputable def truth {W : Type} (M : KripkeModel W ℕ) (ws : List W)
    (φ : Formula ℕ) : List Bool := ws.map fun v => decide (M.Satisfies v φ)

/-- In a model in which every world has the successors `cs` and whose true atoms are recorded by
`worlds`, evaluation from the columns of a stack of formulas accepts exactly when the tokens parse
on that stack to a formula true at the root. -/
private theorem accepting_iff {W : Type} {M : KripkeModel W ℕ} {root : W} {cs : List W}
    (rel : ∀ v u, M.rel v u ↔ u ∈ cs) {worlds : List (List ℕ)} (ts : List ℕ)
    (hatom : ∀ k, k + 3 ∈ ts → worlds.map (fun v => decide (k + 3 ∈ v)) =
      truth M (root :: cs) (.atom k)) (fs : List (Formula ℕ)) :
    accepting (ts.foldl (evalStep worlds) (fs.map (truth M (root :: cs)))) = true ↔
      ∃ φ, parse ts fs = some φ ∧ M.Satisfies root φ := by
  classical
  induction ts generalizing fs with
  | nil => rcases fs with _ | ⟨a, _ | ⟨b, fs⟩⟩ <;> simp [accepting, parse, truth]
  | cons t ts ih =>
    replace ih := ih fun k hk => hatom k (List.mem_cons_of_mem _ hk)
    rw [List.foldl_cons]
    rcases t with _ | _ | _ | k
    · rcases fs with _ | ⟨b, _ | ⟨a, fs⟩⟩
      · simp [parse, accepting_of_nil_mem, evalStep]
      · simp [parse, accepting_of_nil_mem, evalStep]
      · rw [parse, ← ih]
        simp [evalStep, truth, List.zip_map', Function.comp_def]
    · rcases fs with _ | ⟨a, fs⟩
      · simp [parse, accepting_of_nil_mem, evalStep]
      · rw [parse, ← ih]
        simp [evalStep, truth, Function.comp_def]
    · rcases fs with _ | ⟨a, fs⟩
      · simp [parse, accepting_of_nil_mem, evalStep]
      · have hall : (cs.all fun v => decide (M.Satisfies v a)) =
            decide (∀ v ∈ cs, M.Satisfies v a) := by rw [Bool.eq_iff_iff]; simp
        rw [parse, ← ih]
        simp [evalStep, truth, rel, hall, Function.comp_def]
    · rw [parse, ← ih, List.map_cons, ← hatom k List.mem_cons_self]
      simp [evalStep]

/-! ### The verifier -/

private theorem length_evalStep_le (worlds : List (List ℕ)) (stk : List (List Bool)) (t : ℕ) :
    (bitEncode (evalStep worlds stk t)).length ≤
      (bitEncode stk).length + (6 * worlds.length + 1) := by
  unfold evalStep
  rcases stk with _ | ⟨b, _ | ⟨a, stk⟩⟩ <;> split_ifs <;>
    simp [length_bitEncode_cons, length_bitEncode_bits] <;> omega

private theorem length_foldl_evalStep_le (worlds : List (List ℕ)) (ts : List ℕ)
    (stk : List (List Bool)) :
    (bitEncode (ts.foldl (evalStep worlds) stk)).length ≤
      (bitEncode stk).length + ts.length * (6 * worlds.length + 1) := by
  induction ts generalizing stk with
  | nil => simp
  | cons t ts ih =>
    have := ih (evalStep worlds stk t)
    have := length_evalStep_le worlds stk t
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem polyRaw_foldl_evalStep :
    PolyRaw fun q : ModalLogicS5SatisfiabilityInstance × List (List ℕ) =>
      q.1.2.foldl (evalStep q.2) [] := by
  have hzip : PolyRaw fun q : (List (List ℕ) × List (List Bool)) × ℕ =>
      ((q.1.2.drop 1).headD []).zip (q.1.2.headD []) :=
    PolyRaw.comp (f := fun q : (List (List ℕ) × List (List Bool)) × ℕ =>
      ((q.1.2.drop 1).headD [], q.1.2.headD [])) (by fun_prop) .zip
  have hstep : PolyRaw fun q : (List (List ℕ) × List (List Bool)) × ℕ =>
      (q.1.1, evalStep q.1.1 q.1.2 q.2) := by
    unfold evalStep
    fun_prop
  have hfold (c : List (List ℕ) × List (List Bool)) (ts : List ℕ) :
      ts.foldl (fun c t => (c.1, evalStep c.1 c.2 t)) c = (c.1, ts.foldl (evalStep c.1) c.2) := by
    induction ts generalizing c with
    | nil => rfl
    | cons t ts ih => exact ih _
  have h := hstep.foldl (.X * (.C 6 * .X + .C 2)) fun c ts => by
    have h₁ := length_foldl_evalStep_le c.1 ts c.2
    have h₂ := length_le_length_bitEncode c.1
    have h₃ := length_le_length_bitEncode ts
    simp only [hfold, length_bitEncode_prod, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hq : PolyRaw fun q : ModalLogicS5SatisfiabilityInstance × List (List ℕ) =>
      ((q.2, ([] : List (List Bool))), q.1.2) := by fun_prop
  exact (hq.comp h).snd_comp.congr fun q => by rw [hfold]

/-- The certificate lists at least one successor of the root, the tokens name only variables of the
instance, and the formula evaluates to true at the root. -/
private def Certifies (i : ModalLogicS5SatisfiabilityInstance) (worlds : List (List ℕ)) : Prop :=
  2 ≤ worlds.length ∧ (∀ t ∈ i.2, t < i.1 + 3) ∧
    accepting (i.2.foldl (evalStep worlds) []) = true

private theorem test_certifies :
    Test fun q : ModalLogicS5SatisfiabilityInstance × List (List ℕ) => Certifies q.1 q.2 := by
  have heval : PolyRaw fun q : ModalLogicS5SatisfiabilityInstance × List (List ℕ) =>
      accepting (q.1.2.foldl (evalStep q.2) []) := by
    have := polyRaw_foldl_evalStep
    unfold accepting
    fun_prop
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  exact (Test.le (.const 2) Readable.input.snd.len).and
    ((Test.all Readable.input.fst.snd
      (Test.lt Readable.input.snd (Readable.input.fst.fst.fst.add (.const 3)))).and
    ⟨_, PolyRaw.decodeElim (polyCanonical_prod (polyCanonical_prod polyCanonical_nat hc)
      (polyCanonical_list hc)) (polyDecodable_prod (polyDecodable_prod polyDecodable_nat hd)
      (polyDecodable_list hd)) heval false, fun x q hx => by simp [hx]⟩)

private theorem of_certifies {i : ModalLogicS5SatisfiabilityInstance} {worlds : List (List ℕ)}
    (h : Certifies i worlds) : WellFormed i ∧ KD45SatisfiabilityFeasible i := by
  obtain ⟨hlen, hbound, heval⟩ := h
  obtain ⟨root, v, cs, rfl⟩ : ∃ root v cs, worlds = root :: v :: cs := by
    rcases worlds with _ | ⟨root, _ | ⟨v, cs⟩⟩ <;> simp_all
  let M : KripkeModel (List ℕ) ℕ := ⟨⟨root⟩, fun _ u => u ∈ v :: cs, fun u a => a + 3 ∈ u⟩
  obtain ⟨φ, hp, hs⟩ := (accepting_iff (M := M) (root := root) (fun _ _ => Iff.rfl) i.2
    (fun _ _ => by simp [truth, M]) []).mp heval
  exact ⟨⟨by simp [hp], fun t ht _ => by have := hbound t ht; omega⟩, φ, hp, List ℕ, M, root,
    ⟨fun _ => ⟨v, List.mem_cons_self⟩⟩, ⟨fun _ _ _ _ h => h⟩, ⟨fun _ h => h⟩, hs⟩

private theorem exists_certificate {x : List Bool} {i : ModalLogicS5SatisfiabilityInstance}
    (hx : bitDecode x = some i) (hwf : WellFormed i) (h : KD45SatisfiabilityFeasible i) :
    ∃ worlds : List (List ℕ),
      (bitEncode worlds).length ≤ (x.length + 2) * (6 * x.length + 1) ∧ Certifies i worlds := by
  classical
  obtain ⟨φ, hp, W, M, root, hser, htrans, heucl, hsat⟩ := h
  obtain ⟨cluster, hne, hcl, hsat⟩ := small_cluster hser htrans heucl hsat
  have htokens := (decode_pair_fields hx).2
  have hx' := length_afterFrame_le x
  refine ⟨(root :: cluster).map fun v => i.2.filter fun t => decide (M.valuation v (t - 3)), ?_,
    ?_, fun t ht => ?_, (accepting_iff (M := restrictCluster M cluster) (root := root)
      (fun _ _ => Iff.rfl) i.2 (fun k hk => ?_) []).mpr ⟨φ, hp, hsat⟩⟩
  · have hcount := length_boxArgs_parse hp
    have hlen := decoded_list_length_le htokens
    refine (length_bitEncode_list_le (m := 3 * x.length) fun a ha => ?_).trans
      (Nat.mul_le_mul ?_ (by omega))
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
      have := decoded_list_nat_encode_length_le htokens
      have := length_bitEncode_sublist
        (List.filter_sublist (l := i.2) (p := fun t => decide (M.valuation v (t - 3))))
      omega
    · simp at hcount ⊢
      omega
  · have := List.length_pos_iff.mpr hne
    simp
    omega
  · by_cases h3 : 3 ≤ t
    · have := hwf.2 t ht h3
      omega
    · omega
  · simp [truth, restrictCluster, hk]

/-- **KD45 SATISFIABILITY (single-agent belief) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem kd45Satisfiability_mem_NP :
    kd45SatisfiabilityDec ∈ Cslib.Complexity.NP
    := by
  have hd := polyDecodable_list polyDecodable_nat
  obtain ⟨V, hV, h⟩ := Test.verifier test_certifies (polyDecodable_prod polyDecodable_nat hd)
    (polyDecodable_list hd)
  refine ⟨(.X + .C 2) * (.C 6 * .X + .C 1), V, hV, fun x => ?_⟩
  simp only [h, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  cases hx : bitDecode (α := ModalLogicS5SatisfiabilityInstance) x with
  | none => simp [kd45SatisfiabilityDec, hx]
  | some i =>
    simp only [kd45SatisfiabilityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hi⟩
      obtain ⟨worlds, hw, hc⟩ := exists_certificate hx hwf hi
      exact ⟨bitEncode worlds, hw, i, worlds, rfl, bitDecode_bitEncode worlds, hc⟩
    · rintro ⟨_, _, _, _, ⟨⟩, _, hc⟩
      exact of_certifies hc

end MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability
