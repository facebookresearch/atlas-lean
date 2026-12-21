/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.FirstOrder.Symbols
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Nat.Pairing

/-!
# Craig interpolation for first-order sentences

An inseparable pair admits matching finite atomic diagrams. Fresh parameters name values
of the function symbols and witnesses for the finitely many quantified subformulas.
-/

namespace Cslib.Logic.FOLCraigWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Filter

private structure World (L : Language) where
  D : Type
  [str : L.Structure D]

attribute [local instance] World.str

private abbrev Pred (L : Language) (n : ℕ) := (W : World L) → (Fin n → W.D) → Prop

private def eval {L : Language} {n : ℕ} (f : L.BoundedFormula Empty n) : Pred L n :=
  fun _ x => f.Realize Empty.elim x

private def Apart {L : Language} (S : Set L.Symbols) {n : ℕ} (A B : Pred L n) :=
  ∃ f : L.BoundedFormula Empty n, formulaSymbols f ⊆ S ∧
    (∀ W x, A W x → eval f W x) ∧ (∀ W x, B W x → ¬eval f W x)

private theorem symNot {L : Language} {n : ℕ} (f : L.BoundedFormula Empty n) :
    formulaSymbols f.not = formulaSymbols f := by
  change formulaSymbols f ∪ ∅ = _
  simp

private theorem symImp {L : Language} {n : ℕ} (f g : L.BoundedFormula Empty n) :
    formulaSymbols (f.imp g) = formulaSymbols f ∪ formulaSymbols g := rfl

private theorem symInf {L : Language} {n : ℕ} (f g : L.BoundedFormula Empty n) :
    formulaSymbols (f ⊓ g) = formulaSymbols f ∪ formulaSymbols g := by
  change formulaSymbols (f.imp g.not).not = _
  rw [symNot, symImp, symNot]

private theorem symEx {L : Language} {n : ℕ} (f : L.BoundedFormula Empty (n + 1)) :
    formulaSymbols f.ex = formulaSymbols f := by
  change formulaSymbols f.not.all.not = _
  rw [symNot]
  exact symNot f

private theorem sepCases {L : Language} {n : ℕ} {S : Set L.Symbols} {A B : Pred L n}
    (p : L.BoundedFormula Empty n) (hp : formulaSymbols p ⊆ S)
    (yes : Apart S (fun W x => A W x ∧ eval p W x) (fun W x => B W x ∧ eval p W x))
    (no : Apart S (fun W x => A W x ∧ ¬eval p W x) (fun W x => B W x ∧ ¬eval p W x)) :
    Apart S A B := by
  obtain ⟨t, ht, hAt, hBt⟩ := yes
  obtain ⟨f, hf, hAf, hBf⟩ := no
  refine ⟨p.imp t ⊓ p.not.imp f, ?_, ?_, ?_⟩
  · simp only [symInf, symImp, symNot, Set.union_subset_iff]
    exact ⟨⟨hp, ht⟩, hp, hf⟩
  · intro W x ha
    simp only [eval, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
      BoundedFormula.realize_not]
    exact ⟨fun h => hAt W x ⟨ha, h⟩, fun h => hAf W x ⟨ha, h⟩⟩
  · intro W x hb hh
    simp only [eval, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
      BoundedFormula.realize_not] at hh
    by_cases h : eval p W x
    · exact hBt W x ⟨hb, h⟩ (hh.1 h)
    · exact hBf W x ⟨hb, h⟩ (hh.2 h)

private theorem matching {L : Language} {n : ℕ} {S : Set L.Symbols} {A B : Pred L n}
    (ps : List {p : L.BoundedFormula Empty n // formulaSymbols p ⊆ S}) (hi : ¬Apart S A B) :
    ∃ W x V y, A W x ∧ B V y ∧ ∀ p ∈ ps, (eval p.val W x ↔ eval p.val V y) := by
  classical
  induction ps generalizing A B with
  | nil =>
    have ha : ∃ W x, A W x := by
      by_contra! h
      exact hi ⟨.falsum, Set.empty_subset _, fun W x hx => (h W x hx).elim,
        fun _ _ _ => id⟩
    have hb : ∃ W x, B W x := by
      by_contra! h
      exact hi ⟨(.falsum : L.BoundedFormula Empty n).not, by rw [symNot]; exact Set.empty_subset _,
        fun _ _ _ => id, fun W x hx => (h W x hx).elim⟩
    obtain ⟨W, x, hx⟩ := ha
    obtain ⟨V, y, hy⟩ := hb
    exact ⟨W, x, V, y, hx, hy, by simp⟩
  | cons p ps ih =>
    by_cases h : Apart S (fun W x => A W x ∧ eval p.val W x)
        (fun W x => B W x ∧ eval p.val W x)
    · obtain ⟨W, x, V, y, ⟨ha, hp⟩, ⟨hb, hq⟩, hr⟩ := ih (fun hn => hi (sepCases p.val p.2 h hn))
      exact ⟨W, x, V, y, ha, hb, fun q hq' => (List.mem_cons.mp hq').elim
        (fun e => e ▸ iff_of_false hp hq) (hr q)⟩
    · obtain ⟨W, x, V, y, ⟨ha, hp⟩, ⟨hb, hq⟩, hr⟩ := ih h
      exact ⟨W, x, V, y, ha, hb, fun q hq' => (List.mem_cons.mp hq').elim
        (fun e => e ▸ iff_of_true hp hq) (hr q)⟩

private theorem termFinite {L : Language} {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) :
    (termSymbols t).Finite := by
  induction t with
  | var => exact Set.finite_empty
  | func f ts ih => exact (Set.finite_singleton _).union (Set.finite_iUnion ih)

private theorem symFinite {L : Language} {n : ℕ} (f : L.BoundedFormula Empty n) :
    (formulaSymbols f).Finite := by
  induction f with
  | falsum => exact Set.finite_empty
  | equal t s => exact (termFinite t).union (termFinite s)
  | rel r ts => exact (Set.finite_singleton _).union (Set.finite_iUnion fun i => termFinite (ts i))
  | imp _ _ h k => exact h.union k
  | all _ h => exact h

private def varAt {L : Language} {n : ℕ} (i : Fin n) : L.Term (Empty ⊕ Fin n) := .var (.inr i)

private def relAt {L : Language} {k n : ℕ} (r : L.Relations k) (v : Fin k → Fin n) :
    L.BoundedFormula Empty n := .rel r (fun i => varAt (v i))

private def funAt {L : Language} {k n : ℕ} (f : L.Functions k) (v : Fin k → Fin n) (j : Fin n) :
    L.BoundedFormula Empty n := .equal (.func f (fun i => varAt (v i))) (varAt j)

private def eqAt {L : Language} {n : ℕ} (i j : Fin n) : L.BoundedFormula Empty n :=
  .equal (varAt i) (varAt j)

private def ar {L : Language} : L.Symbols → ℕ := Sum.elim Sigma.fst Sigma.fst

private abbrev DiagramIndex {L : Language} (S : Set L.Symbols) (n : ℕ) :=
  (Fin n × Fin n) ⊕ (Σ s : S, (Fin (ar s.val) → Fin n) × Option (Fin n))

private def observation {L : Language} {S : Set L.Symbols} {n : ℕ} :
    DiagramIndex S n → L.BoundedFormula Empty n
  | .inl (i, j) => eqAt i j
  | .inr ⟨⟨.inl ⟨_, f⟩, _⟩, v, some j⟩ => funAt f v j
  | .inr ⟨⟨.inl _, _⟩, _, none⟩ => .falsum
  | .inr ⟨⟨.inr ⟨_, r⟩, _⟩, v, _⟩ => relAt r v

private theorem observation_sym {L : Language} {S : Set L.Symbols} {n : ℕ}
    (t : DiagramIndex S n) : formulaSymbols (observation t) ⊆ S := by
  rcases t with ⟨i, j⟩ | ⟨⟨⟨k, f⟩ | ⟨k, r⟩, hs⟩, v, o⟩
  · simp [observation, eqAt, varAt, formulaSymbols, termSymbols]
  · cases o <;> simp [observation, funAt, formulaSymbols, termSymbols, varAt, hs]
  · simp [observation, relAt, formulaSymbols, termSymbols, varAt, hs]

private theorem atomicMatching {L : Language} {S : Set L.Symbols} (fin : S.Finite) {n : ℕ}
    {A B : Pred L n} (hi : ¬Apart S A B) : ∃ W x V y, A W x ∧ B V y ∧
      ∀ t : DiagramIndex S n, eval (observation t) W x ↔ eval (observation t) V y := by
  classical
  let := fin.fintype
  let := Fintype.ofFinite (DiagramIndex S n)
  let obs (t : DiagramIndex S n) : {p : L.BoundedFormula Empty n // formulaSymbols p ⊆ S} :=
    ⟨observation t, observation_sym t⟩
  obtain ⟨W, x, V, y, ha, hb, he⟩ := matching (Finset.univ.toList.map obs) hi
  exact ⟨W, x, V, y, ha, hb, fun t => he (obs t) (List.mem_map.mpr ⟨t, by simp, rfl⟩)⟩

private def inhabitedSentence (L : Language) : L.Sentence :=
  ((eqAt (L := L) (0 : Fin 1) 0)).ex

private theorem inhabited_eval {L : Language} (W : World L) (x : Fin 0 → W.D) :
    eval (inhabitedSentence L) W x ↔ Nonempty W.D := by
  simp [inhabitedSentence, eval, BoundedFormula.realize_ex, eqAt, varAt,
    BoundedFormula.Realize, Term.realize]

private theorem sentence_eval {L : Language} (W : World L) (p : L.Sentence) (x : Fin 0 → W.D) :
    (W.D ⊨ p) ↔ eval p W x := by
  unfold Sentence.Realize Formula.Realize eval
  exact iff_of_eq (congrArg₂ (fun (v : Empty → W.D) (xs : Fin 0 → W.D) =>
    BoundedFormula.Realize p v xs)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _))

private theorem nullRel {L : Language} (W : World L) (r : L.Relations 0) (xs : Fin 0 → W.D) :
    W.str.RelMap r xs ↔ W.str.RelMap r Fin.elim0 := by rw [Subsingleton.elim xs Fin.elim0]

private theorem emptyAgree {L : Language} (W V : World L) [IsEmpty W.D] [IsEmpty V.D]
    (φ : L.Sentence) (agree : ∀ r : L.Relations 0,
      Sum.inr ⟨0, r⟩ ∈ formulaSymbols φ →
      (W.str.RelMap r Fin.elim0 ↔ V.str.RelMap r Fin.elim0)) :
    eval φ W Fin.elim0 ↔ eval φ V Fin.elim0 := by
  cases φ with
  | falsum => rfl
  | equal t _ => exact isEmptyElim (t.realize (Sum.elim Empty.elim Fin.elim0) : W.D)
  | @rel _ k r ts =>
    cases k with
    | zero =>
      have ht := agree r (Set.mem_union_left _ (Set.mem_singleton _))
      exact (nullRel W r _).trans (ht.trans (nullRel V r _).symm)
    | succ k => exact isEmptyElim ((ts 0).realize (Sum.elim Empty.elim Fin.elim0) : W.D)
  | imp p q =>
    exact imp_congr (emptyAgree W V p fun r hr => agree r (Or.inl hr))
      (emptyAgree W V q fun r hr => agree r (Or.inr hr))
  | all p =>
    exact ⟨fun _ a => isEmptyElim a, fun _ a => isEmptyElim a⟩

private theorem emptySep {L : Language} (φ ψ : L.Sentence)
    (h : ∀ (M : Type) [L.Structure M], (M ⊨ φ) → (M ⊨ ψ)) :
    Apart (formulaSymbols φ ∩ formulaSymbols ψ)
      (fun W (_ : Fin 0 → W.D) => (W.D ⊨ φ) ∧ ¬Nonempty W.D)
      (fun W _ => ¬(W.D ⊨ ψ) ∧ ¬Nonempty W.D) := by
  classical
  by_contra bad
  obtain ⟨W, x, V, y, ⟨hp, hem⟩, ⟨hq, hen⟩, same⟩ :=
    atomicMatching ((symFinite φ).inter_of_left _) bad
  have : IsEmpty W.D := not_nonempty_iff.mp hem
  have : IsEmpty V.D := not_nonempty_iff.mp hen
  let st : L.Structure W.D := {
    funMap := W.str.funMap
    RelMap := fun {k} r xs => if Sum.inr ⟨k, r⟩ ∈ formulaSymbols φ then W.str.RelMap r xs
      else V.str.RelMap r (fun i => isEmptyElim (xs i)) }
  let Z : World L := { D := W.D, str := st }
  have hz : IsEmpty Z.D := inferInstanceAs (IsEmpty W.D)
  have hw (r : L.Relations 0) (hr : Sum.inr ⟨0, r⟩ ∈ formulaSymbols φ) :
      Z.str.RelMap r Fin.elim0 ↔ W.str.RelMap r Fin.elim0 := by
    change (if Sum.inr ⟨0, r⟩ ∈ formulaSymbols φ then _ else _) ↔ _
    rw [ite_eq_left hr]
  have hv (r : L.Relations 0) (hr : Sum.inr ⟨0, r⟩ ∈ formulaSymbols ψ) :
      Z.str.RelMap r Fin.elim0 ↔ V.str.RelMap r Fin.elim0 := by
    by_cases hl : Sum.inr ⟨0, r⟩ ∈ formulaSymbols φ
    · rw [hw r hl]
      have e := same (.inr ⟨⟨.inr ⟨0, r⟩, hl, hr⟩, Fin.elim0, none⟩)
      change W.str.RelMap r _ ↔ V.str.RelMap r _ at e
      exact (nullRel W r _).symm.trans (e.trans (nullRel V r _))
    · change (if Sum.inr ⟨0, r⟩ ∈ formulaSymbols φ then _ else _) ↔ _
      rw [ite_eq_right hl]
      exact nullRel V r _
  have a := (emptyAgree Z W φ hw).mpr ((sentence_eval W φ _).mp hp)
  have b := @h Z.D Z.str ((sentence_eval Z φ _).mpr a)
  exact hq ((sentence_eval V ψ _).mpr ((emptyAgree Z V ψ hv).mp ((sentence_eval Z ψ _).mp b)))

private structure Op (L : Language) where
  arity : ℕ
  val (W : World L) (inh : Nonempty W.D) (v : Fin arity → W.D) : W.D

private def fnOp {L : Language} {k : ℕ} (f : L.Functions k) : Op L :=
  ⟨k, fun W _ v => W.str.funMap f v⟩

private noncomputable def counter {L : Language} {n : ℕ} (p : L.BoundedFormula Empty (n + 1)) :
    Op L := by
  classical
  exact ⟨n, fun W inh v => if h : ∃ d, ¬eval p W (Fin.snoc v d) then h.choose else inh.some⟩

private theorem counter_spec {L : Language} {n : ℕ} (p : L.BoundedFormula Empty (n + 1))
    (W : World L) (inh : Nonempty W.D) (v : Fin n → W.D) :
    eval p W (Fin.snoc v ((counter p).val W inh v)) → eval p.all W v := by
  classical
  by_cases h : ∃ d, ¬eval p W (Fin.snoc v d)
  · simp [counter, h, h.choose_spec]
  · exact fun _ d => by_contra fun hh => h ⟨d, hh⟩

private def tOps {L : Language} {n : ℕ} : L.Term (Empty ⊕ Fin n) → List (Op L)
  | .var _ => []
  | .func f ts => fnOp f :: (List.ofFn fun i => tOps (ts i)).flatten

private noncomputable def ops {L : Language} {n : ℕ} : L.BoundedFormula Empty n → List (Op L)
  | .falsum => []
  | .equal t s => tOps t ++ tOps s
  | .rel _ ts => (List.ofFn fun i => tOps (ts i)).flatten
  | .imp p q => ops p ++ ops q
  | .all p => counter p :: ops p

private abbrev Menu (L : Language) := Bool → List (Op L)

private abbrev Job {L : Language} (m : Menu L) :=
  Σ b : Bool, Σ i : Fin (m b).length, Fin ((m b)[i]).arity → ℕ

-- Only one side chooses the interpretation of a fresh parameter. Its index exceeds every
-- argument index, so forgetting it is an existential or universal projection of a separator.
private noncomputable def ticket {L : Language} {m : Menu L} (a : Job m) : ℕ :=
  Nat.pair (Encodable.encode a) (Finset.univ.sup a.2.2) + 1

private theorem ticket_inj {L : Language} {m : Menu L} : Function.Injective (@ticket L m) := by
  intro a b h
  exact Encodable.encode_injective ((Nat.pair_eq_pair.mp (Nat.succ.inj h)).1)

private theorem before {L : Language} {m : Menu L} (a : Job m) (i) : a.2.2 i < ticket a := by
  exact Nat.lt_succ_of_le ((Finset.le_sup (f := a.2.2) (Finset.mem_univ i)).trans
    (Nat.right_le_pair _ _))

private def laws {L : Language} (m : Menu L) (b : Bool) {n : ℕ} (W : World L)
    (inh : Nonempty W.D) (x : Fin n → W.D) :=
  ∀ (a : Job m) (side : a.1 = b) (hn : ticket a < n),
    x ⟨ticket a, hn⟩ = ((m a.1)[a.2.1]).val W inh
      (fun i => x ⟨a.2.2 i, (before a i).trans hn⟩)

private theorem extendLaws {L : Language} {m : Menu L} {b : Bool} {n : ℕ}
    {W : World L} {inh : Nonempty W.D} {x : Fin n → W.D} (hx : laws m b W inh x) (d : W.D)
    (hd : ∀ (a : Job m) (_ : a.1 = b) (e : ticket a = n),
      d = ((m a.1)[a.2.1]).val W inh (fun i => x ⟨a.2.2 i, e ▸ before a i⟩)) :
    laws m b W inh (Fin.snoc x d) := by
  intro a side hn
  have hs (k : ℕ) (hk : k < n) :
      @Fin.snoc n (fun _ => W.D) x d (⟨k, hk⟩ : Fin n).castSucc = x ⟨k, hk⟩ :=
    @Fin.snoc_castSucc n (fun _ => W.D) d x ⟨k, hk⟩
  by_cases e : ticket a = n
  · subst n
    change @Fin.snoc (ticket a) (fun _ => W.D) x d (Fin.last (ticket a)) = _
    rw [Fin.snoc_last]
    exact (hd a side rfl).trans (congrArg _ (funext fun i => (hs _ (before a i)).symm))
  · have hlt : ticket a < n := by omega
    exact (hs _ hlt).trans ((hx a side hlt).trans (congrArg _
      (funext fun i => (hs _ ((before a i).trans hlt)).symm)))

private theorem someNext {L : Language} {m : Menu L} {b : Bool} {n : ℕ} {W : World L}
    {inh : Nonempty W.D} {x : Fin n → W.D} (hx : laws m b W inh x) :
    ∃ d, laws m b W inh (Fin.snoc x d) := by
  classical
  by_cases h : ∃ a : Job m, ticket a = n
  · obtain ⟨a, e⟩ := h
    refine ⟨((m a.1)[a.2.1]).val W inh (fun i => x ⟨a.2.2 i, e ▸ before a i⟩),
      extendLaws hx _ ?_⟩
    intro c _ ec
    obtain rfl := ticket_inj (ec.trans e.symm)
    rfl
  · exact ⟨inh.some, extendLaws hx _ fun a _ e => (h ⟨a, e⟩).elim⟩

private def sideClass {L : Language} (m : Menu L) (C : Bool → World L → Prop) (b : Bool)
    (n : ℕ) : Pred L n := fun W x => C b W ∧ ∃ inh : Nonempty W.D, laws m b W inh x

private theorem stages {L : Language} {S : Set L.Symbols} (m : Menu L)
    (C : Bool → World L → Prop)
    (hi : ¬Apart S (fun W (_ : Fin 0 → W.D) => C false W ∧ Nonempty W.D)
      (fun W _ => C true W ∧ Nonempty W.D)) (n : ℕ) :
    ¬Apart S (sideClass m C false n) (sideClass m C true n) := by
  induction n with
  | zero =>
    rintro ⟨p, hp, ha, hb⟩
    apply hi
    refine ⟨p, hp, fun W x hx => ha W x ⟨hx.1, hx.2, ?_⟩,
      fun W x hx => hb W x ⟨hx.1, hx.2, ?_⟩⟩ <;> intro _ _ he <;> omega
  | succ n ih =>
    rintro ⟨p, hp, ha, hb⟩
    apply ih
    by_cases H : ∃ a : Job m, a.1 = true ∧ ticket a = n
    · obtain ⟨a, hs, he⟩ := H
      refine ⟨p.all, hp, ?_, ?_⟩
      · rintro W x ⟨hc, inh, hx⟩ d
        apply ha W (Fin.snoc x d) ⟨hc, inh, extendLaws hx d ?_⟩
        intro a' hs' he'
        have eq := ticket_inj (he'.trans he.symm)
        subst a'
        simp_all
      · rintro W x ⟨hc, inh, hx⟩ hh
        obtain ⟨d, hd⟩ := someNext hx
        exact hb W _ ⟨hc, inh, hd⟩ (hh d)
    · refine ⟨p.ex, (symEx p) ▸ hp, ?_, ?_⟩
      · rintro W x ⟨hc, inh, hx⟩
        obtain ⟨d, hd⟩ := someNext hx
        exact BoundedFormula.realize_ex.mpr ⟨d, ha W _ ⟨hc, inh, hd⟩⟩
      · rintro W x ⟨hc, inh, hx⟩ hh
        obtain ⟨d, hd⟩ := BoundedFormula.realize_ex.mp hh
        exact hb W _ ⟨hc, inh, extendLaws hx d (fun a hs he => (H ⟨a, hs, he⟩).elim)⟩ hd

private structure Sample (L : Language) (n : ℕ) where
  W : World L
  inh : Nonempty W.D
  xs : Fin n → W.D

private noncomputable def Sample.atName {L : Language} {n : ℕ} (s : Sample L n) (i : ℕ) : s.W.D :=
  if h : i < n then s.xs ⟨i, h⟩ else s.inh.some

-- An ultrafilter extending the tails selects coherent truth values from the finite diagrams.
-- Only names, not elements of an ambient ultraproduct, enter the quotient carrier.
private noncomputable abbrev U : Filter ℕ := hyperfilter ℕ

private theorem large (k : ℕ) : ∀ᶠ n in U, k < n :=
  (eventually_gt_atTop k).filter_mono (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)

private theorem largeTuple {k : ℕ} (v : Fin k → ℕ) : ∀ᶠ n in U, ∀ i, v i < n :=
  eventually_all.mpr fun i => large (v i)

private theorem limCongr {p q : ℕ → Prop} (h : ∀ᶠ n in U, p n ↔ q n) :
    (∀ᶠ n in U, p n) ↔ ∀ᶠ n in U, q n :=
  ⟨fun hp => (h.and hp).mono fun _ hn => hn.1.mp hn.2,
   fun hq => (h.and hq).mono fun _ hn => hn.1.mpr hn.2⟩

private theorem limImp (p q : ℕ → Prop) :
    (∀ᶠ n in U, p n → q n) ↔ ((∀ᶠ n in U, p n) → ∀ᶠ n in U, q n) := by
  classical
  constructor
  · exact fun h hp => (h.and hp).mono fun _ hn => hn.1 hn.2
  · intro h
    have he : ∀ᶠ n in U, ∃ b : Bool, p n ↔ b = true :=
      .of_forall fun n => ⟨decide (p n), by simp⟩
    obtain ⟨b, hb⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ)).mp he
    cases b with
    | false => exact hb.mono fun _ hn hp => Bool.false_ne_true (hn.mp hp) |>.elim
    | true => exact (h (hb.mono fun _ hn => hn.mpr rfl)).mono fun _ hq _ => hq

private abbrev Samples (L : Language) := (n : ℕ) → Bool → Sample L n

private def EqObs {L : Language} (s : Samples L) (b : Bool) (i j : ℕ) :=
  ∀ᶠ n in U, (s n b).atName i = (s n b).atName j

private def FnObs {L : Language} (s : Samples L) (b : Bool) {k : ℕ}
    (f : L.Functions k) (v : Fin k → ℕ) (j : ℕ) :=
  ∀ᶠ n in U, (s n b).atName j = (s n b).W.str.funMap f ((s n b).atName ∘ v)

private def RelObs {L : Language} (s : Samples L) (b : Bool) {k : ℕ}
    (r : L.Relations k) (v : Fin k → ℕ) :=
  ∀ᶠ n in U, (s n b).W.str.RelMap r ((s n b).atName ∘ v)

private structure LimitData {L : Language} (m : Menu L) (S : Set L.Symbols)
    (s : Samples L) : Prop where
  closed (b) (o : Op L) (ho : o ∈ m b) (v : Fin o.arity → ℕ) : ∃ j,
    ∀ᶠ n in U, (s n b).atName j = o.val (s n b).W (s n b).inh ((s n b).atName ∘ v)
  eqv (i j) : EqObs s false i j ↔ EqObs s true i j
  fnEq {k} (f : L.Functions k) (hf : Sum.inl ⟨k, f⟩ ∈ S) (v j) :
    FnObs s false f v j ↔ FnObs s true f v j
  relEq {k} (r : L.Relations k) (hr : Sum.inr ⟨k, r⟩ ∈ S) (v) :
    RelObs s false r v ↔ RelObs s true r v

private theorem samplesExist {L : Language} {S : Set L.Symbols} (fin : S.Finite) (m : Menu L)
    (C : Bool → World L → Prop)
    (hi : ¬Apart S (fun W (_ : Fin 0 → W.D) => C false W ∧ Nonempty W.D)
      (fun W _ => C true W ∧ Nonempty W.D)) :
    ∃ s : Samples L, (∀ n b, C b (s n b).W) ∧ LimitData m S s := by
  classical
  have step (n : ℕ) : ∃ d : Bool → Sample L n,
      (∀ b, C b (d b).W ∧ laws m b (d b).W (d b).inh (d b).xs) ∧
      ∀ t : DiagramIndex S n, eval (observation t) (d false).W (d false).xs ↔
        eval (observation t) (d true).W (d true).xs := by
    obtain ⟨W, x, V, y, ⟨hw, dw, hx⟩, ⟨hv, dv, hy⟩, ha⟩ := atomicMatching fin (stages m C hi n)
    refine ⟨fun b => bif b then ⟨V, dv, y⟩ else ⟨W, dw, x⟩, ?_, ha⟩
    rintro (_ | _)
    · exact ⟨hw, hx⟩
    · exact ⟨hv, hy⟩
  choose s hs agree using step
  refine ⟨s, fun n b => (hs n b).1, ?_, ?_, ?_, ?_⟩
  · intro b o ho v
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ho
    let a : Job m := ⟨b, i, v⟩
    refine ⟨ticket a, ?_⟩
    filter_upwards [large (ticket a), largeTuple v] with n hn hv
    simpa [Sample.atName, hn, Function.comp_def, hv, a] using (hs n b).2 a rfl hn
  · intro i j
    apply limCongr
    filter_upwards [large i, large j] with n hi hj
    simpa [eval, observation, eqAt, varAt, BoundedFormula.Realize, Term.realize,
      Sample.atName, hi, hj] using agree n (.inl (⟨i, hi⟩, ⟨j, hj⟩))
  · intro k f hf v j
    apply limCongr
    filter_upwards [largeTuple v, large j] with n hv hj
    let t : DiagramIndex S n := .inr ⟨⟨.inl ⟨k, f⟩, hf⟩, fun i => ⟨v i, hv i⟩, some ⟨j, hj⟩⟩
    simpa [t, eval, observation, funAt, varAt, BoundedFormula.Realize, Term.realize, Sample.atName,
      hv, hj, Function.comp_def, eq_comm] using agree n t
  · intro k r hr v
    apply limCongr
    filter_upwards [largeTuple v] with n hv
    let t : DiagramIndex S n := .inr ⟨⟨.inr ⟨k, r⟩, hr⟩, fun i => ⟨v i, hv i⟩, none⟩
    simpa [t, eval, observation, relAt, varAt, BoundedFormula.Realize, Term.realize, Sample.atName,
      hv, Function.comp_def] using agree n t

private def eqSetoid {L : Language} (s : Samples L) : Setoid ℕ where
  r := EqObs s false
  iseqv := ⟨fun _ => .of_forall fun _ => rfl, fun h => h.mono fun _ => Eq.symm,
    fun h k => (h.and k).mono fun _ ⟨h₁, h₂⟩ => h₁.trans h₂⟩

private abbrev Dom {L : Language} (s : Samples L) := Quotient (eqSetoid s)

private noncomputable abbrev rep {L : Language} {s : Samples L} (d : Dom s) : ℕ := d.out

private noncomputable def readFn {L : Language} (s : Samples L) (b : Bool) {k : ℕ}
    (f : L.Functions k) (v : Fin k → ℕ) : ℕ := by
  classical
  exact if h : ∃ j, FnObs s b f v j then h.choose else 0

private noncomputable def pick {L : Language} (T : Bool → Set L.Symbols) (z : L.Symbols) : Bool :=
  @decide (z ∉ T false) (Classical.propDecidable _)

private theorem picked {L : Language} {T : Bool → Set L.Symbols} {z : L.Symbols} {b : Bool}
    (hz : z ∈ T b) (P : Bool → Prop) (swap : z ∈ T false ∩ T true → (P false ↔ P true)) :
    P (pick T z) ↔ P b := by
  classical
  cases b <;> by_cases h : z ∈ T false <;> simp_all [pick]

-- Atomic agreement covers relations and the graphs of shared functions. Function values
-- are names modulo equality; a function outside both vocabularies needs no prescribed value.
private noncomputable def joint {L : Language} (T : Bool → Set L.Symbols) (s : Samples L) :
    World L where
  D := Dom s
  str := {
    funMap := fun {k} f v => Quotient.mk (eqSetoid s) (readFn s (pick T (.inl ⟨k, f⟩)) f (rep ∘ v))
    RelMap := fun {k} r v => RelObs s (pick T (.inr ⟨k, r⟩)) r (rep ∘ v) }

private structure Transfer {L : Language} (Z : World L) (s : Samples L) (b : Bool)
    (T : Set L.Symbols) (m : List (Op L)) (lift : (i : ℕ) → Z.D → (s i b).W.D) : Prop where
  eqv (d e) : d = e ↔ ∀ᶠ i in U, lift i d = lift i e
  fnVal {k} (f : L.Functions k) (hf : Sum.inl ⟨k, f⟩ ∈ T) (ho : fnOp f ∈ m) (v : Fin k → Z.D) :
    ∀ᶠ i in U, lift i (Z.str.funMap f v) = (s i b).W.str.funMap f (lift i ∘ v)
  relVal {k} (r : L.Relations k) (hr : Sum.inr ⟨k, r⟩ ∈ T) (v : Fin k → Z.D) :
    Z.str.RelMap r v ↔ ∀ᶠ i in U, (s i b).W.str.RelMap r (lift i ∘ v)
  witness (o : Op L) (ho : o ∈ m) (v : Fin o.arity → Z.D) : ∃ d : Z.D,
    ∀ᶠ i in U, lift i d = o.val (s i b).W (s i b).inh (lift i ∘ v)

private theorem jointTransfer {L : Language} {m : Menu L} {T : Bool → Set L.Symbols}
    {s : Samples L} (ds : LimitData m (T false ∩ T true) s) (b : Bool) :
    Transfer (joint T s) s b (T b) (m b) (fun n d => (s n b).atName (rep d)) := by
  classical
  have E (i j : ℕ) : EqObs s false i j ↔ EqObs s b i j := by
    cases b <;> first | rfl | exact ds.eqv i j
  have out (j : ℕ) : EqObs s b (rep (Quotient.mk (eqSetoid s) j)) j :=
    (E _ _).mp (Quotient.exact (Quotient.out_eq (Quotient.mk (eqSetoid s) j)))
  constructor
  · intro d e
    refine Iff.trans ?_ (E _ _)
    constructor
    · rintro rfl
      exact (eqSetoid s).refl _
    · intro h
      exact (Quotient.out_eq d).symm.trans ((Quotient.sound h).trans (Quotient.out_eq e))
  · intro k f hf ho v
    let a := rep ∘ v
    let sel := pick T (.inl ⟨k, f⟩)
    have same (j : ℕ) : FnObs s sel f a j ↔ FnObs s b f a j :=
      picked hf (fun c => FnObs s c f a j) (fun hs => ds.fnEq f hs a j)
    obtain ⟨j, hj⟩ := ds.closed b (fnOp f) ho a
    have he : ∃ j, FnObs s sel f a j := ⟨j, (same j).mpr hj⟩
    have hr : FnObs s sel f a (readFn s sel f a) := by simpa [readFn, he] using he.choose_spec
    exact ((out _).and ((same _).mp hr)).mono fun _ ⟨h₁, h₂⟩ => h₁.trans h₂
  · intro k r hr v
    exact picked hr (fun c => RelObs s c r (rep ∘ v)) (fun hs => ds.relEq r hs _)
  · intro o ho v
    obtain ⟨j, hj⟩ := ds.closed b o ho (rep ∘ v)
    exact ⟨Quotient.mk (eqSetoid s) j, ((out j).and hj).mono fun _ ⟨h₁, h₂⟩ => h₁.trans h₂⟩

private abbrev termVal {L : Language} {n : ℕ} (W : World L) (x : Fin n → W.D)
    (t : L.Term (Empty ⊕ Fin n)) := t.realize (Sum.elim Empty.elim x)

private theorem memArgs {α : Type*} {k : ℕ} (f : Fin k → List α) {i : Fin k} {a : α}
    (h : a ∈ f i) : a ∈ (List.ofFn f).flatten :=
  List.mem_flatten.mpr ⟨f i, List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩

private theorem termTransfer {L : Language} {Z : World L} {s : Samples L} {b T m lift}
    (H : Transfer Z s b T m lift) {n : ℕ} (t : L.Term (Empty ⊕ Fin n))
    (ht : termSymbols t ⊆ T) (hm : ∀ o ∈ tOps t, o ∈ m) (x : Fin n → Z.D) :
    ∀ᶠ i in U, lift i (termVal Z x t) = termVal (s i b).W (lift i ∘ x) t := by
  induction t with
  | var y => cases y with
    | inl e => exact e.elim
    | inr j => exact .of_forall fun _ => rfl
  | func f ts ih =>
    have hargs : ∀ᶠ i in U, ∀ j, lift i (termVal Z x (ts j)) =
        termVal (s i b).W (lift i ∘ x) (ts j) := by
      apply eventually_all.mpr
      intro j
      exact ih j (fun z hz => ht (Or.inr (Set.mem_iUnion.mpr ⟨j, hz⟩)))
        (fun o ho => hm o (List.mem_cons_of_mem _ (memArgs _ ho)))
    have hfn := H.fnVal f (ht (Or.inl rfl)) (hm _ List.mem_cons_self)
      (fun j => termVal Z x (ts j))
    filter_upwards [hargs, hfn] with i hi hf
    exact hf.trans (congrArg ((s i b).W.str.funMap f) (funext hi))

private theorem formulaTransfer {L : Language} {Z : World L} {s : Samples L} {b T m lift}
    (H : Transfer Z s b T m lift) {n : ℕ} (p : L.BoundedFormula Empty n)
    (ht : formulaSymbols p ⊆ T) (hm : ∀ o ∈ ops p, o ∈ m) (x : Fin n → Z.D) :
    eval p Z x ↔ ∀ᶠ i in U, eval p (s i b).W (lift i ∘ x) := by
  induction p with
  | falsum => exact ⟨False.elim, fun hh => hh.exists.elim fun _ hi => hi⟩
  | equal t q =>
    have ha := termTransfer H t (fun z hz => ht (Or.inl hz))
      (fun o ho => hm o (List.mem_append_left _ ho)) x
    have hb := termTransfer H q (fun z hz => ht (Or.inr hz))
      (fun o ho => hm o (List.mem_append_right _ ho)) x
    refine (H.eqv (termVal Z x t) (termVal Z x q)).trans (limCongr ?_)
    filter_upwards [ha, hb] with i h₁ h₂
    change _ ↔ termVal _ _ t = termVal _ _ q
    rw [h₁, h₂]
  | rel r ts =>
    have hargs : ∀ᶠ i in U, ∀ j, lift i (termVal Z x (ts j)) =
        termVal (s i b).W (lift i ∘ x) (ts j) := by
      apply eventually_all.mpr
      intro j
      exact termTransfer H (ts j) (fun z hz => ht (Or.inr (Set.mem_iUnion.mpr ⟨j, hz⟩)))
        (fun o ho => hm o (memArgs _ ho)) x
    refine (H.relVal r (ht (Or.inl rfl)) (fun j => termVal Z x (ts j))).trans (limCongr ?_)
    filter_upwards [hargs] with i hi
    exact iff_of_eq (congrArg ((s i b).W.str.RelMap r) (funext hi))
  | imp p q ip iq =>
    have a := ip (fun z hz => ht (Or.inl hz)) (fun o ho => hm o (List.mem_append_left _ ho)) x
    have c := iq (fun z hz => ht (Or.inr hz)) (fun o ho => hm o (List.mem_append_right _ ho)) x
    exact (imp_congr a c).trans (limImp _ _).symm
  | all p ip =>
    have body (d : Z.D) := ip ht (fun o ho => hm o (List.mem_cons_of_mem _ ho)) (Fin.snoc x d)
    have transport (i : ℕ) (d : Z.D) :
        lift i ∘ Fin.snoc x d = Fin.snoc (lift i ∘ x) (lift i d) := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [Function.comp_def]
    constructor
    · intro hall
      obtain ⟨d, hd⟩ := H.witness (counter p) (hm _ List.mem_cons_self) x
      filter_upwards [(body d).mp (hall d), hd] with i hb hname
      apply counter_spec p _ (s i b).inh _
      rwa [transport, hname] at hb
    · intro hall d
      apply (body d).mpr
      filter_upwards [hall] with i hi
      rw [transport]
      exact hi (lift i d)

/-- Craig interpolation for first-order logic: if the sentence `φ` semantically entails
the sentence `ψ`, there is an interpolant sentence `θ` entailed by `φ` and entailing
`ψ`, using only the function and relation symbols occurring in both `φ` and `ψ`
(`formulaSymbols`). The propositional case is proved in
`CSLibExt/Logics/Propositional/NaturalDeduction/Interpolation.lean`
(`exists_interpolant_cpl`), and the propositional-to-first-order bridge is in
`CSLibExt/Logics/FirstOrder/PropositionalBridge.lean`; the first-order proof must
additionally handle quantifiers, terms, and equality, e.g. via a Henkin
construction or via cut elimination and Maehara's lemma.
Source: W. Craig, "Three uses of the Herbrand-Gentzen theorem in relating model theory
and proof theory", Journal of Symbolic Logic 22 (1957), 269-285; see also H. Enderton,
A Mathematical Introduction to Logic, 2nd ed., Academic Press, 2001, §2.5. -/
public theorem fol_craig_interpolation {L : FirstOrder.Language}
    {φ ψ : L.Sentence}
    (h : ∀ (M : Type) [L.Structure M], (M ⊨ φ) → (M ⊨ ψ)) :
    ∃ θ : L.Sentence,
      (∀ (M : Type) [L.Structure M], (M ⊨ φ) → (M ⊨ θ)) ∧
        (∀ (M : Type) [L.Structure M], (M ⊨ θ) → (M ⊨ ψ)) ∧
        formulaSymbols θ ⊆ formulaSymbols φ ∩ formulaSymbols ψ := by
  classical
  let f (b : Bool) := bif b then ψ else φ
  let T (b : Bool) := formulaSymbols (f b)
  let C (b : Bool) (W : World L) := bif b then ¬(W.D ⊨ ψ) else (W.D ⊨ φ)
  let S := T false ∩ T true
  have pos : Apart S (fun W (_ : Fin 0 → W.D) => C false W ∧ Nonempty W.D)
      (fun W _ => C true W ∧ Nonempty W.D) := by
    by_contra hi
    obtain ⟨s, hs, ds⟩ := samplesExist ((symFinite φ).inter_of_left _) (fun b => ops (f b)) C hi
    let Z := joint T s
    have tr (b : Bool) := formulaTransfer (jointTransfer (T := T) ds b) (f b)
      (fun _ hz => hz) (fun _ ho => ho) Fin.elim0
    have hzφ : Z.D ⊨ φ := (sentence_eval Z φ _).mpr ((tr false).mpr
      (.of_forall fun i => (sentence_eval _ φ _).mp (hs i false)))
    have hzψ := @h Z.D Z.str hzφ
    obtain ⟨i, hi⟩ := ((tr true).mp ((sentence_eval Z ψ _).mp hzψ)).exists
    exact hs i true ((sentence_eval _ ψ _).mpr hi)
  let p := inhabitedSentence L
  have hp : formulaSymbols p ⊆ S := by
    change formulaSymbols ((eqAt (L := L) (0 : Fin 1) 0).ex) ⊆ S
    rw [symEx]
    simp [eqAt, varAt, termSymbols, formulaSymbols]
  have total : Apart S (fun W (_ : Fin 0 → W.D) => C false W) (fun W _ => C true W) := by
    apply sepCases p hp
    · simpa only [p, inhabited_eval] using pos
    · simp only [p, inhabited_eval]
      exact emptySep φ ψ h
  obtain ⟨θ, ht, ha, hb⟩ := total
  refine ⟨θ, ?_, ?_, ht⟩
  · intro M st hm
    let W : World L := { D := M, str := st }
    exact (sentence_eval W θ _).mpr (ha W Fin.elim0 hm)
  · intro M st hm
    let W : World L := { D := M, str := st }
    exact by_contra fun hn => hb W Fin.elim0 hn ((sentence_eval W θ _).mp hm)

end Cslib.Logic.FOLCraigWanted
