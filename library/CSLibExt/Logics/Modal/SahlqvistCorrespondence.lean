/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Sahlqvist
public import CSLibExt.Logics.Modal.StandardTranslation

/-!
# Sahlqvist correspondence

A true antecedent has a finite support: a list of boxed atoms together with their source
worlds. Shrinking the valuation to the union of the corresponding accessibility cones keeps
that antecedent true. The possible lists of atom/depth pairs are fixed by the syntax, so
checking the implication on these valuations quantifies only over worlds. We carry out the
standard translation with these cones substituted for the atom predicates, and take the
universal closure only after handling the outer Sahlqvist connectives pointwise.
-/

namespace Cslib.Logic.SahlqvistWanted

open FirstOrder FirstOrder.Language Cslib.Modal

private abbrev Sat {A W : Type} (r : W → W → Prop) (v : W → A → Prop) (w : W) :=
  (⟨⟨w⟩, r, v⟩ : KripkeModel W A).Satisfies w

private theorem polarity {A W : Type} {r : W → W → Prop} {v u : W → A → Prop}
    (h : v ≤ u) (φ : Cslib.Modal.Formula A) :
    (IsPositive φ → ∀ w, Sat r v w φ → Sat r u w φ) ∧
    (IsNegative φ → ∀ w, Sat r u w φ → Sat r v w φ) := by
  induction φ with
  | atom a => exact ⟨fun _ w => h w a, fun hn => False.elim hn⟩
  | bot => exact ⟨fun _ _ => id, fun _ _ => id⟩
  | imp φ ψ ih jh =>
    exact ⟨fun hp w f x => jh.1 hp.2 w (f (ih.2 hp.1 w x)),
      fun hn w f x => jh.2 hn.2 w (f (ih.1 hn.1 w x))⟩
  | box φ ih =>
    exact ⟨fun hp _ f x hx => ih.1 hp x (f x hx), fun hn _ f x hx => ih.2 hn x (f x hx)⟩

private def Reach {W : Type} (r : W → W → Prop) : ℕ → W → W → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, r x z ∧ Reach r k z y

private theorem boxed_iff {A W : Type} (r : W → W → Prop) (v : W → A → Prop) (a : A)
    (k : ℕ) (x : W) : Sat r v x (boxPow k (.atom a)) ↔ ∀ y, Reach r k x y → v y a := by
  induction k generalizing x with
  | zero => simp [Reach, boxPow, Sat]
  | succ k ih =>
    change (∀ z, r x z → Sat r v z (boxPow k (.atom a))) ↔ _
    simp only [ih, Reach]
    exact ⟨fun h y ⟨z, hx, hy⟩ => h z hx y hy, fun h z hx y hy => h y ⟨z, hx, hy⟩⟩

private abbrev Seeds (A X : Type) := List ((A × ℕ) × X)

private def lower {A W : Type} (r : W → W → Prop) (s : Seeds A W) (y : W) (a : A) : Prop :=
  ∃ t ∈ s, t.1.1 = a ∧ Reach r t.1.2 t.2 y

private theorem lower_append {A W : Type} (r : W → W → Prop) (s t : Seeds A W) :
    lower r (s ++ t) = lower r s ⊔ lower r t := by
  funext y a
  apply propext
  change (∃ q ∈ s ++ t, _) ↔ (∃ q ∈ s, _) ∨ (∃ q ∈ t, _)
  simp only [List.mem_append]
  grind

-- Only the types of the seeds (atom and depth), not their worlds, occur in a shape.
private def Supported {A : Type} (φ : Cslib.Modal.Formula A) : Prop :=
  ∃ shapes : List (List (A × ℕ)), ∀ (W : Type) (r : W → W → Prop) (v : W → A → Prop) w,
    Sat r v w φ → ∃ s : Seeds A W, s.map Prod.fst ∈ shapes ∧ lower r s ≤ v ∧
      ∀ u, lower r s ≤ u → u ≤ v → Sat r u w φ

private theorem supported {A : Type} {φ : Cslib.Modal.Formula A}
    (hφ : IsSahlqvistAntecedent φ) : Supported φ := by
  induction hφ with
  | boxedAtom a k =>
    refine ⟨[(a, k)] :: [], ?_⟩
    intro W r v w h
    refine ⟨[((a, k), w)], by simp, ?_, ?_⟩
    · intro y p hp
      obtain ⟨q, hq, ha, hr⟩ := hp
      simp only [List.mem_singleton] at hq
      subst q
      subst p
      exact (boxed_iff r v a k w).mp h y hr
    · intro u hu _
      exact (boxed_iff r u a k w).mpr fun y hy => hu y a ⟨((a, k), w), by simp, rfl, hy⟩
  | ofNegative φ hn =>
    refine ⟨[] :: [], ?_⟩
    intro W r v w h
    exact ⟨[], by simp, fun _ _ hy => by simp [lower] at hy,
      fun u _ huv => (polarity (r := r) huv φ).2 hn w h⟩
  | and φ ψ _ _ ih jh =>
    obtain ⟨ts, ht⟩ := ih
    obtain ⟨us, hu⟩ := jh
    refine ⟨ts.flatMap (fun t => us.map (t ++ ·)), ?_⟩
    intro W r v w h
    obtain ⟨hφ, hψ⟩ := (KripkeModel.satisfies_and _ _ _ _).mp h
    obtain ⟨s, hs, hsv, hsφ⟩ := ht W r v w hφ
    obtain ⟨t, ht, htv, htψ⟩ := hu W r v w hψ
    refine ⟨s ++ t, ?_, ?_, ?_⟩
    · rw [List.map_append]
      exact List.mem_flatMap.mpr ⟨_, hs, List.mem_map.mpr ⟨_, ht, rfl⟩⟩
    · rw [lower_append]
      exact sup_le hsv htv
    · intro u hlu huv
      rw [lower_append, sup_le_iff] at hlu
      exact (KripkeModel.satisfies_and _ _ _ _).mpr ⟨hsφ u hlu.1 huv, htψ u hlu.2 huv⟩
  | or φ ψ _ _ ih jh =>
    obtain ⟨ts, ht⟩ := ih
    obtain ⟨us, hu⟩ := jh
    refine ⟨ts ++ us, ?_⟩
    intro W r v w h
    rcases (KripkeModel.satisfies_or _ _ _ _).mp h with hφ | hψ
    · obtain ⟨s, hs, hv, hsat⟩ := ht W r v w hφ
      exact ⟨s, List.mem_append.mpr (.inl hs), hv, fun u hl hr =>
        (KripkeModel.satisfies_or _ _ _ _).mpr (.inl (hsat u hl hr))⟩
    · obtain ⟨s, hs, hv, hsat⟩ := hu W r v w hψ
      exact ⟨s, List.mem_append.mpr (.inr hs), hv, fun u hl hr =>
        (KripkeModel.satisfies_or _ _ _ _).mpr (.inr (hsat u hl hr))⟩
  | dia φ _ ih =>
    obtain ⟨ts, ht⟩ := ih
    refine ⟨ts, ?_⟩
    intro W r v w h
    obtain ⟨y, hr, hy⟩ := (KripkeModel.satisfies_dia _ _ _).mp h
    obtain ⟨s, hs, hv, hsat⟩ := ht W r v y hy
    exact ⟨s, hs, hv, fun u hl hu =>
      (KripkeModel.satisfies_dia _ _ _).mpr ⟨y, hr, hsat u hl hu⟩⟩

-- The function-symbol universe of the frame language is polymorphic, even though
-- it has no function symbols. Keep the construction uniform in this universe.
universe u

-- First-order definability in an open context of n world variables.
private abbrev Property (n : ℕ) := (W : Type) → (W → W → Prop) → (Fin n → W) → Prop

private def Express {n : ℕ} (P : Property n) : Prop :=
  ∃ θ : (frameLanguage.{u}).BoundedFormula Empty n, ∀ W r e,
    @BoundedFormula.Realize frameLanguage.{u} W (frameStructure r) Empty n θ default e ↔ P W r e

private theorem Express.congr {n : ℕ} {P Q : Property n} (h : Express.{u} P)
    (eqv : ∀ W r e, P W r e ↔ Q W r e) : Express.{u} Q := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨θ, fun W r e => (hθ W r e).trans (eqv W r e)⟩

private theorem falseE {n : ℕ} : @Express.{u} n (fun _ _ _ => False) :=
  ⟨⊥, fun _ _ _ => Iff.rfl⟩

private theorem impE {n : ℕ} {P Q : Property n} (h : Express.{u} P) (j : Express.{u} Q) :
    Express.{u} (fun W r e => P W r e → Q W r e) := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨η, hη⟩ := j
  exact ⟨θ.imp η, fun W r e => imp_congr (hθ W r e) (hη W r e)⟩

private theorem andE {n : ℕ} {P Q : Property n} (h : Express.{u} P) (j : Express.{u} Q) :
    Express.{u} (fun W r e => P W r e ∧ Q W r e) := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨η, hη⟩ := j
  refine ⟨θ ⊓ η, fun W r e => ?_⟩
  let _ : frameLanguage.{u}.Structure W := frameStructure r
  exact BoundedFormula.realize_inf.trans ((hθ W r e).and (hη W r e))

private theorem orE {n : ℕ} {P Q : Property n} (h : Express.{u} P) (j : Express.{u} Q) :
    Express.{u} (fun W r e => P W r e ∨ Q W r e) := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨η, hη⟩ := j
  refine ⟨θ ⊔ η, fun W r e => ?_⟩
  let _ : frameLanguage.{u}.Structure W := frameStructure r
  exact BoundedFormula.realize_sup.trans ((hθ W r e).or (hη W r e))

private theorem allE {n : ℕ} {P : Property (n + 1)} (h : Express.{u} P) :
    Express.{u} (fun W r e => ∀ x : W, P W r (Fin.snoc e x)) := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨θ.all, fun W r e => forall_congr' fun x => hθ W r (Fin.snoc e x)⟩

private theorem exE {n : ℕ} {P : Property (n + 1)} (h : Express.{u} P) :
    Express.{u} (fun W r e => ∃ x : W, P W r (Fin.snoc e x)) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨θ.ex, fun W r e => ?_⟩
  let _ : frameLanguage.{u}.Structure W := frameStructure r
  exact BoundedFormula.realize_ex.trans (exists_congr fun x => hθ W r (Fin.snoc e x))

private theorem edgeE {n : ℕ} (i j : Fin n) : Express.{u} (fun _ r e => r (e i) (e j)) :=
  ⟨.rel FrameRelations.relR ![.var (.inr i), .var (.inr j)], fun _ _ _ => Iff.rfl⟩

private theorem reachE (k : ℕ) {n : ℕ} (i j : Fin n) :
    Express.{u} (fun _ r e => Reach r k (e i) (e j)) := by
  induction k generalizing n with
  | zero => exact ⟨.equal (.var (.inr i)) (.var (.inr j)), fun _ _ _ => Iff.rfl⟩
  | succ k ih =>
    apply (exE (andE (edgeE i.castSucc (Fin.last n)) (ih (Fin.last n) j.castSucc))).congr
    intro W r e
    simp [Reach]

private def assign {A X Y : Type} (f : X → Y) (s : Seeds A X) : Seeds A Y :=
  s.map fun t => (t.1, f t.2)

private theorem assign_snoc {A W : Type} {n : ℕ} (s : Seeds A (Fin n)) (e : Fin n → W) (x : W) :
    assign (Fin.snoc e x) (assign Fin.castSucc s) = assign e s := by
  simp [assign, List.map_map, Function.comp_def]

private theorem lowerE {A : Type} {n : ℕ} (s : Seeds A (Fin n)) (j : Fin n) (p : A) :
    Express.{u} (fun _ r e => lower r (assign e s) (e j) p) := by
  induction s with
  | nil => exact falseE.congr (by simp [lower, assign])
  | cons t s ih =>
    obtain ⟨⟨a, k⟩, i⟩ := t
    by_cases ha : a = p
    · apply (orE (reachE k i j) ih).congr
      simp [lower, assign, ha]
    · apply ih.congr
      simp [lower, assign, ha]

-- Standard translation with the finite union of cones substituted for each atom.
private theorem translate {A : Type} (φ : Cslib.Modal.Formula A) {n : ℕ}
    (i : Fin n) (s : Seeds A (Fin n)) :
    Express.{u} (fun _ r e => Sat r (lower r (assign e s)) (e i) φ) := by
  induction φ generalizing n with
  | atom p => exact lowerE s i p
  | bot => exact falseE
  | imp φ ψ ih jh => exact impE (ih i s) (jh i s)
  | box φ ih =>
    apply (allE (impE (edgeE i.castSucc (Fin.last n))
      (ih (Fin.last n) (assign Fin.castSucc s)))).congr
    intro W r e
    change (∀ x : W, _ → _) ↔
      ∀ x : W, r (e i) x → Sat r (lower r (assign e s)) x φ
    simp [assign_snoc]

-- Quantify the source of every remaining boxed atom. The prefix already names worlds
-- in scope; the suffix is instantiated by fresh bound variables, one for each label.
private theorem checkShape {A : Type} (φ : Cslib.Modal.Formula A) (tags : List (A × ℕ))
    {n : ℕ} (i : Fin n) (s : Seeds A (Fin n)) : Express.{u} (fun W r e =>
      ∀ t : Seeds A W, t.map Prod.fst = tags → Sat r (lower r (assign e s ++ t)) (e i) φ) := by
  induction tags generalizing n with
  | nil =>
    apply (translate φ i s).congr
    intro W r e
    simp
  | cons tag tags ih =>
    apply (allE (ih i.castSucc (assign Fin.castSucc s ++ [(tag, Fin.last n)]))).congr
    intro W r e
    simp only [assign, List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last, List.append_assoc, List.cons_append,
      List.nil_append]
    constructor
    · intro h t ht
      cases t with
      | nil => simp at ht
      | cons q t =>
        obtain ⟨label, x⟩ := q
        simp only [List.map_cons, List.cons.injEq] at ht
        obtain ⟨heq, htail⟩ := ht
        subst tag
        exact h x t htail
    · intro h x t ht
      exact h ((tag, x) :: t) (by simp [ht])

private theorem checkShapes {A : Type} (φ : Cslib.Modal.Formula A) (shapes : List (List (A × ℕ)))
    {n : ℕ} (i : Fin n) : Express.{u} (fun W r e => ∀ s : Seeds A W,
      s.map Prod.fst ∈ shapes → Sat r (lower r s) (e i) φ) := by
  induction shapes with
  | nil => exact (impE falseE falseE).congr (by simp)
  | cons tag shapes ih =>
    apply (andE (checkShape φ tag i []) ih).congr
    intro W r e
    simp only [assign, List.map_nil, List.nil_append, List.mem_cons]
    grind

private theorem implicationE {A : Type} {α β : Cslib.Modal.Formula A}
    (hα : IsSahlqvistAntecedent α) (hβ : IsPositive β) {n : ℕ} (i : Fin n) :
    Express.{u} (fun W r e => ∀ v : W → A → Prop, Sat r v (e i) (α.imp β)) := by
  obtain ⟨shapes, hs⟩ := supported hα
  apply (checkShapes (α.imp β) shapes i).congr
  intro W r e
  constructor
  · intro h v ha
    obtain ⟨s, ht, hv, hu⟩ := hs W r v (e i) ha
    exact (polarity (r := r) hv β).1 hβ (e i) (h s ht (hu _ le_rfl hv))
  · intro h s _
    exact h (lower r s)

private theorem agree {A W : Type} {r : W → W → Prop} {v u : W → A → Prop}
    (φ : Cslib.Modal.Formula A) (h : ∀ x a, a ∈ φ.atoms → (v x a ↔ u x a)) (w : W) :
    Sat r v w φ ↔ Sat r u w φ := by
  induction φ generalizing w with
  | atom a => exact h w a (Set.mem_singleton a)
  | bot => rfl
  | imp φ ψ ih jh =>
    exact imp_congr (ih (fun x a ha => h x a (Or.inl ha)) w)
      (jh (fun x a ha => h x a (Or.inr ha)) w)
  | box φ ih =>
    exact forall_congr' fun x => imp_congr_right fun _ => ih h x

private theorem disjoint_or {A W : Type} {r : W → W → Prop} {φ ψ : Cslib.Modal.Formula A}
    (hd : Disjoint φ.atoms ψ.atoms) (w : W) :
    ((∀ v, Sat r v w φ) ∨ (∀ v, Sat r v w ψ)) ↔ ∀ v, Sat r v w (φ.or ψ) := by
  classical
  simp only [Sat, KripkeModel.satisfies_or]
  constructor
  · rintro (h | h) v
    · exact Or.inl (h v)
    · exact Or.inr (h v)
  · intro h
    by_contra! hn
    obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := hn
    let mix (x : W) (a : A) := if a ∈ φ.atoms then v x a else u x a
    rcases h mix with hm | hm
    · apply hv ((agree (r := r) (v := mix) (u := v) φ ?_ w).mp hm)
      intro x a ha
      simp [mix, ha]
    · apply hu ((agree (r := r) (v := mix) (u := u) ψ ?_ w).mp hm)
      intro x a ha
      have hn : a ∉ φ.atoms := fun hφ => Set.disjoint_left.mp hd hφ ha
      simp [mix, hn]

private theorem pointwise {A : Type} {φ : Cslib.Modal.Formula A} (hφ : IsSahlqvist φ)
    {n : ℕ} (i : Fin n) : Express.{u} (fun W r e => ∀ v : W → A → Prop, Sat r v (e i) φ) := by
  induction hφ generalizing n with
  | impl h =>
    obtain ⟨α, β, ha, hb, rfl⟩ := h
    exact implicationE ha hb i
  | and _ _ ih jh =>
    apply (andE (ih i) (jh i)).congr
    intro W r e
    simp [Sat, forall_and]
  | or _ _ hd ih jh =>
    exact (orE (ih i) (jh i)).congr fun _ _ e => disjoint_or hd (e i)
  | box _ ih =>
    apply (allE (impE (edgeE i.castSucc (Fin.last n)) (ih (Fin.last n)))).congr
    intro W r e
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact ⟨fun h v x hx => h x hx v, fun h x hx v => h v x hx⟩

private theorem closeRoot {A : Type} (φ : Cslib.Modal.Formula A)
    (hp : Express.{u} (fun W r e => ∀ v : W → A → Prop, Sat r v (e (Fin.last 0)) φ)) :
    ∃ ψ : frameLanguage.{u}.Sentence, ∀ (W : Type) (r : W → W → Prop),
      @Sentence.Realize _ W (frameStructure r) ψ ↔ ∀ (v : W → A → Prop) w, Sat r v w φ := by
  obtain ⟨θ, ht⟩ := hp
  refine ⟨θ.all, fun W r => ?_⟩
  let _ : frameLanguage.{u}.Structure W := frameStructure r
  change (∀ w : W, θ.Realize default (Fin.snoc default w)) ↔ _
  have hw (w : W) := ht W r (Fin.snoc default w)
  simp only [Fin.snoc_last] at hw
  exact ⟨fun h v w => (hw w).mp (h w) v, fun h w => (hw w).mpr fun v => h v w⟩

/-- Sahlqvist correspondence: every Sahlqvist modal formula has a first-order frame
correspondent. "Sahlqvist" here is `IsSahlqvist`: Sahlqvist implications closed
under `∧`, `□`, and `∨` with disjoint atoms (`Formula.atoms`); there is no outer `◇`
closure and no arbitrary disjunction. For a Sahlqvist formula `φ`, there is a
sentence `ψ` over the frame language (binary `R` only) such that, for every frame
`(W, rel)`, `ψ` holds in the
frame iff `φ` holds at every world under every valuation on that frame. The
quantification over valuations `val` and worlds `w` is on the right side of the
`iff`: `ψ` is a fixed frame sentence, and it must not depend on a single pointed
model (a single valuation can flip `φ`, e.g. axiom B on a non-symmetric frame).
Correspondence alone is what is stated here: canonicity and completeness are
separate claims, not asserted by this statement.
Source: H. Sahlqvist, "Completeness and Correspondence in the First and Second Order
Semantics for Modal Logic", in Proceedings of the Third Scandinavian Logic Symposium,
North-Holland, 1975, 110-143; see also P. Blackburn, M. de Rijke, Y. Venema, Modal
Logic, Cambridge University Press, 2001, §3.6. -/
public theorem sahlqvist_correspondence {Atom : Type}
    (φ : Cslib.Modal.Formula Atom) (hφ : IsSahlqvist φ) :
    ∃ ψ : frameLanguage.Sentence,
      ∀ (W : Type) (rel : W → W → Prop),
        @Sentence.Realize frameLanguage W (frameStructure rel) ψ ↔
        ∀ (val : W → Atom → Prop) (w : W),
          (⟨⟨w⟩, rel, val⟩ : Cslib.Modal.KripkeModel W Atom).Satisfies w φ := by
  exact closeRoot φ (pointwise hφ (Fin.last 0))

end Cslib.Logic.SahlqvistWanted
