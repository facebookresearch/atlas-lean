/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.EssentiallyUninterpreted

/-!
# Projection models for ground instantiation

Let `F` be a finite list of clauses with ground instantiation `F*`, and let `M` interpret the
signature extended by the seed constants. A projection family has, for each active slot, a
projection of the carrier onto the values in `M` of the terms in the relevant domain of the slot.
The projection extension of `M` keeps the carriers and the interpreted symbols of `M`, and projects
each argument of an uninterpreted symbol before applying that symbol.

* `projectionExtension`: the extension of `M` by a family of maps on the slots.
* `IsProjectionFamily`: the conditions on the maps; `exists_isProjectionFamily` constructs a family.
* `projectionExtension_agrees`: for `F` essentially uninterpreted and a projection family, the
  extension agrees with `M` on the ground terms of `F*`, and evaluates each non-variable term of a
  clause of `F` as `M` does under the projected assignment.

## References

* [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability Modulo
  Theories* (Section 3)][ge2009complete] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Logic.EssentiallyUninterpreted

open TypedFirstOrder

universe u v w x

variable {σ : Type u} {L : Signature.{u, v} σ} {V : σ → Type w}

/-! ### Subterm occurrences -/

/-- A term is a site of itself, at the given position. -/
theorem self_mem_termSites {s : σ} (p : Option (Position L s)) (t : Term L V [] s) :
    ⟨s, p, t⟩ ∈ termSites p t := by
  cases t <;> exact Or.inl rfl

/-- The sites of a term occurring inside another term are sites of the outer term. -/
theorem termSites_subset {s t : σ} {p : Option (Position L s)} {q : Option (Position L t)}
    {e : Term L V [] s} : (e' : Term L V [] t) → ⟨s, p, e⟩ ∈ termSites q e' →
    termSites p e ⊆ termSites q e'
  | .free _, h => by
    obtain h | h := h
    · cases h
      exact Set.Subset.rfl
    · exact h.elim
  | .bound i, _ => nomatch i
  | .app _ ts, h => by
    obtain h | ⟨i, h⟩ := h
    · cases h
      exact Set.Subset.rfl
    · exact fun _ hz => Or.inr ⟨i, termSites_subset (ts i) h hz⟩

/-- The arguments of a function application occurring in a clause occur in that clause, at the
argument positions of the function symbol. -/
theorem Clause.mem_sites_app_arg {C : Clause L V} {s : σ} {d : List σ} {p : Option (Position L s)}
    {f : L.Functions d s} {ts : (i : Fin d.length) → Term L V [] (d.get i)}
    (h : ⟨s, p, .app f ts⟩ ∈ C.sites) (i : Fin d.length) :
    ⟨d.get i, some (.func f i), ts i⟩ ∈ C.sites := by
  have hi : (⟨d.get i, some (.func f i), ts i⟩ : Site L V) ∈ termSites p (.app f ts) :=
    Or.inr ⟨i, self_mem_termSites _ _⟩
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, hl, ?_⟩
  rcases l with ⟨_, _ | _⟩
  · exact hs.imp (fun h => termSites_subset _ h hi) (fun h => termSites_subset _ h hi)
  · exact hs.imp fun _ h => termSites_subset _ h hi

/-! ### Projection extensions -/

/-- The argument position of the seeded signature given by the same original symbol and index. -/
def Position.toSeeded {s : σ} : Position L s → Position (seededSignature L) s
  | .func f i => .func (L := seededSignature L) (SeedFunction.original f) i
  | .rel r i => .rel (L := seededSignature L) r i

/-- The value `M⟦t⟧` of a closed term `t` in an interpretation `M` of the seeded signature. -/
def groundValue (M : Interpretation.{u, v, x} (seededSignature L)) {s : σ} (t : Ground L s) :
    M.Carrier s :=
  t.eval M (fun _ e => nomatch e) (fun {s} (i : BoundVariable [] s) => nomatch i)

/-- The interpretation of the original signature obtained from an interpretation of the seeded
signature by forgetting the added constants. -/
def originalReduct (M : Interpretation.{u, v, x} (seededSignature L)) :
    Interpretation.{u, v, x} L where
  Carrier := M.Carrier
  nonempty_carrier := M.nonempty_carrier
  function f := M.function (SeedFunction.original f)
  RelMap {d} (r : L.Relations d) := M.RelMap (L := seededSignature L) r

/-- The value `M{x ↦ v x}⟦t⟧` of a term `t` of the original signature in an interpretation `M` of
the seeded signature, under an assignment `v` of its free variables. -/
def termValue (M : Interpretation.{u, v, x} (seededSignature L)) (v : ∀ s, V s → M.Carrier s)
    {s : σ} (t : Term L V [] s) : M.Carrier s :=
  t.eval (originalReduct M) v (fun {s} (i : BoundVariable [] s) => nomatch i)

open Classical in
/-- The extension `M^π` of an interpretation `M` of the seeded signature by a map `π j` for each
slot `j`. It has the carriers of `M`, and interprets each symbol of the original signature that is
not uninterpreted, and each added constant, as `M` does. An uninterpreted function or relation
symbol is applied as in `M` after its `i`-th argument is mapped by `π` at its `i`-th argument
position. The maps are arbitrary here; `IsProjectionFamily` states the conditions on them.

Source: [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability
Modulo Theories* (Section 3, the π-extensions)][ge2009complete] (not read; unverified). -/
noncomputable def projectionExtension {F : List (Clause L V)} (U : FreeSymbols L)
    (M : Interpretation.{u, v, x} (seededSignature L))
    (π : ∀ s, Slot F s → M.Carrier s → M.Carrier s) :
    Interpretation.{u, v, x} (seededSignature L) where
  Carrier := M.Carrier
  nonempty_carrier := M.nonempty_carrier
  function {d s} (f : SeedFunction L d s) := match f with
    | .original f => fun v => M.function (SeedFunction.original f)
        (fun i => if U.function f then π _ (.arg (.func f i)) (v i) else v i)
    | .fresh hd h => M.function (SeedFunction.fresh hd h)
  RelMap {d} (r : L.Relations d) v := M.RelMap (L := seededSignature L) r
    (fun i => if U.relation r then π _ (.arg (.rel r i)) (v i) else v i)

section Extension

variable {F : List (Clause L V)} {U : FreeSymbols L}
  (M : Interpretation.{u, v, x} (seededSignature L))
  (π : ∀ s, Slot F s → M.Carrier s → M.Carrier s)

/-- An uninterpreted function symbol of the extension projects its arguments and then applies the
function of `M`. -/
theorem projectionExtension_function {d : List σ} {s : σ} {f : L.Functions d s}
    (hf : U.function f) (v : (i : Fin d.length) → M.Carrier (d.get i)) :
    (projectionExtension U M π).function (SeedFunction.original f) v =
      M.function (SeedFunction.original f) (fun i => π _ (.arg (.func f i)) (v i)) := by
  simp [projectionExtension, hf]

/-- A function symbol that is not uninterpreted is the same in the extension as in `M`. -/
theorem projectionExtension_function_of_not {d : List σ} {s : σ} {f : L.Functions d s}
    (hf : ¬ U.function f) (v : (i : Fin d.length) → M.Carrier (d.get i)) :
    (projectionExtension U M π).function (SeedFunction.original f) v =
      M.function (SeedFunction.original f) v := by
  simp [projectionExtension, hf]

/-- An uninterpreted relation symbol of the extension holds of a tuple exactly when the relation of
`M` holds of the projected tuple. -/
theorem projectionExtension_relMap {d : List σ} {r : L.Relations d}
    (hr : U.relation r) (v : (i : Fin d.length) → M.Carrier (d.get i)) :
    (projectionExtension U M π).RelMap (L := seededSignature L) r v ↔
      M.RelMap (L := seededSignature L) r (fun i => π _ (.arg (.rel r i)) (v i)) := by
  simp [projectionExtension, hr]

/-- A relation symbol that is not uninterpreted is the same in the extension as in `M`. -/
theorem projectionExtension_relMap_of_not {d : List σ} {r : L.Relations d}
    (hr : ¬ U.relation r) (v : (i : Fin d.length) → M.Carrier (d.get i)) :
    (projectionExtension U M π).RelMap (L := seededSignature L) r v ↔
      M.RelMap (L := seededSignature L) r v := by
  simp [projectionExtension, hr]

end Extension

/-- The conditions on the projections `π` for an interpretation `M` of the seeded signature, a
clause list `F`, its uninterpreted symbols `U` and its seed choice `a`. For every active slot `j`,
the map `π j` takes its values in the set `M(D j)` of the values in `M` of the terms in the
relevant domain `D j`, and fixes every element of that set; so it is a projection onto `M(D j)`.
Whenever a variable `y` of clause `k` occurs immediately at an uninterpreted argument position `p`,
the maps at the slots of `y` in clause `k` and of `p` are equal. Nothing is asked at inactive
slots, namely variables that do not occur in their clause and argument positions of interpreted
symbols.

Source: [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability
Modulo Theories* (Section 3, the projection functions)][ge2009complete] (not read; unverified). -/
structure IsProjectionFamily {F : List (Clause L V)} (U : FreeSymbols L) (a : Seeds F)
    (M : Interpretation.{u, v, x} (seededSignature L))
    (π : ∀ s, Slot F s → M.Carrier s → M.Carrier s) : Prop where
  /-- The projection of an active slot takes its values among the values of the relevant terms. -/
  mem_image {s} (j : Slot F s) (b : M.Carrier s) :
    j.Active U → π s j b ∈ groundValue M '' relevantDomains U a j
  /-- The projection of an active slot fixes the value of each relevant term. -/
  apply_groundValue {s} (j : Slot F s) (g : Ground L s) :
    j.Active U → g ∈ relevantDomains U a j → π s j (groundValue M g) = groundValue M g
  /-- The projections of a variable of a clause and of an uninterpreted argument position at which
  it occurs immediately are equal. -/
  variable_eq (k : Fin F.length) {s} (p : Position L s) (y : V s) :
    p.isFree U → ⟨s, some p, .free y⟩ ∈ F[k].sites → π s (.var k y) = π s (.arg p)

/-- Every interpretation of the seeded signature has a projection family, for every clause list,
choice of uninterpreted symbols and seed choice. The seeds guarantee that the relevant domain of
every active slot is nonempty, so that there is a value to project onto. -/
theorem exists_isProjectionFamily {F : List (Clause L V)} (U : FreeSymbols L) (a : Seeds F)
    (M : Interpretation.{u, v, x} (seededSignature L)) :
    ∃ π : ∀ s, Slot F s → M.Carrier s → M.Carrier s, IsProjectionFamily U a M π := by
  have hr (s : σ) (D : Set (Ground L s)) : ∃ r : M.Carrier s → M.Carrier s,
      D.Nonempty → (∀ b, r b ∈ groundValue M '' D) ∧
        ∀ g ∈ D, r (groundValue M g) = groundValue M g := by
    classical
    by_cases hD : D.Nonempty
    · obtain ⟨g₀, h₀⟩ := hD
      refine ⟨fun b => if b ∈ groundValue M '' D then b else groundValue M g₀, fun _ => ⟨?_, ?_⟩⟩
      · intro b
        by_cases hb : b ∈ groundValue M '' D
        · simp only [hb, ite_true]
        · simpa only [hb, ite_false] using Set.mem_image_of_mem _ h₀
      · intro g hg
        simp only [Set.mem_image_of_mem (groundValue M) hg, ite_true]
    · exact ⟨id, fun h => (hD h).elim⟩
  choose r hr using hr
  refine ⟨fun s j => r s (relevantDomains U a j), ?_, ?_, ?_⟩
  · exact fun j b hj => (hr _ _ (relevantDomains_nonempty U a j hj)).1 b
  · exact fun j g hj hg => (hr _ _ (relevantDomains_nonempty U a j hj)).2 g hg
  · intro k s p y hp hy
    exact congrArg (r s) ((leastDomains_solution U (addedSeeds U a)).variable_eq k p y hp hy)

/-! ### Ground arguments lie in the relevant domains -/

/-- In any solution `D` of the set constraints, a grounding allowed by `D` at clause `k` sends a
term that occurs immediately at an uninterpreted argument position `p` of that clause to an
element of `D (arg p)`. -/
theorem Solution.mem_arg_of_grounds {F : List (Clause L V)} {U : FreeSymbols L}
    {seeds D : Domains F} (hD : Solution U seeds D) {k : Fin F.length} {ρ : Grounding L V}
    (hρ : Allowed D k ρ) {s : σ} {p : Position L s} (hp : p.isFree U) {t : Term L V [] s}
    (ht : ⟨s, some p, t⟩ ∈ F[k].sites) {g : Ground L s} (hg : Grounds ρ t g) : g ∈ D (.arg p) := by
  cases hg with
  | var hy =>
    rw [← hD.variable_eq k p _ hp ht]
    exact hρ _ _ _ hy
  | app h => exact hD.application k p _ _ hp ht ρ _ hρ (.app h)

/-- The closed term `g` has its uninterpreted arguments in `D`: each term at an uninterpreted
argument position `p` inside `g` is in `D (arg p)`. The occurrence of `g` itself is not
constrained. -/
private def ArgumentsIn {F : List (Clause L V)} (U : FreeSymbols L) (D : Domains F) {s : σ}
    (g : Ground L s) : Prop :=
  ∀ t (p : Position L t) (e : Ground L t), p.isFree U →
    ⟨t, some p.toSeeded, e⟩ ∈ termSites none g → e ∈ D (.arg p)

/-- A site of a term is the occurrence of the term itself or a site strictly inside it, and the
latter does not depend on the position of the term. -/
private theorem mem_termSites_none {s : σ} {p : Option (Position L s)} {t : Term L V [] s}
    {z : Site L V} (hz : z ∈ termSites p t) : z = ⟨s, p, t⟩ ∨ z ∈ termSites none t := by
  cases t with
  | free _ => exact hz.imp_right False.elim
  | bound i => nomatch i
  | app f ts => exact hz.imp_right Or.inr

/-- The original position of a position of the seeded signature; an added constant has none. -/
private def Position.ofSeeded {s : σ} : Position (seededSignature L) s → Option (Position L s)
  | .func f i => match f with
    | .original f => some (.func f i)
    | .fresh _ _ => none
  | .rel r i => some (.rel (L := L) r i)

/-- An original position is recovered from its image in the seeded signature. -/
private theorem Position.ofSeeded_toSeeded {s : σ} (p : Position L s) :
    p.toSeeded.ofSeeded = some p := by
  cases p <;> rfl

/-- Distinct original positions of one sort have distinct images in the seeded signature. -/
private theorem Position.toSeeded_injective {s : σ} :
    Function.Injective (Position.toSeeded (L := L) (s := s)) := fun p q h =>
  Option.some.inj (by rw [← p.ofSeeded_toSeeded, h, q.ofSeeded_toSeeded])

/-- Let the closed term `e'` have its uninterpreted arguments in `D`, and let `e'` itself be in
`D (arg q)` if the position `q` is uninterpreted. If `e` occurs at the image of an uninterpreted
position `p` among the sites of `e'` placed at the image of `q`, then `e` is in `D (arg p)`. -/
private theorem mem_arg_of_site {F : List (Clause L V)} {U : FreeSymbols L} {D : Domains F}
    {s t : σ} {p : Position L t} {q : Position L s} {e : Ground L t} {e' : Ground L s}
    (hp : p.isFree U) (hq : q.isFree U → e' ∈ D (.arg q)) (he : ArgumentsIn U D e')
    (h : ⟨t, some p.toSeeded, e⟩ ∈ termSites (some q.toSeeded) e') : e ∈ D (.arg p) := by
  obtain h | h := mem_termSites_none h
  · obtain rfl : t = s := congrArg Sigma.fst h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨hpq, rfl⟩ := h
    obtain rfl := Position.toSeeded_injective hpq
    exact hq hp
  · exact he t p e hp h

/-- In a solution `D`, let the grounding `ρ` be allowed by `D` at clause `k`, and let every term
that `ρ` assigns have its uninterpreted arguments in `D`. Then so has the grounding under `ρ` of
every term occurring in clause `k`. -/
private theorem Solution.argumentsIn_of_grounds {F : List (Clause L V)} {U : FreeSymbols L}
    {seeds D : Domains F} (hD : Solution U seeds D) {k : Fin F.length} {ρ : Grounding L V}
    (hρ : Allowed D k ρ) (hρ' : ∀ s y g, ρ s y = some g → ArgumentsIn U D g) {s : σ}
    {t : Term L V [] s} {g : Ground L s} (hg : Grounds ρ t g) {q : Option (Position L s)}
    (ht : ⟨s, q, t⟩ ∈ F[k].sites) : ArgumentsIn U D g := by
  induction hg with
  | var hy => exact hρ' _ _ _ hy
  | @app d s f ts gs h ih =>
    intro t p e hp he
    obtain he | ⟨i, he⟩ := he
    · cases he
    · exact mem_arg_of_site (q := .func f i) hp
        (fun hq => hD.mem_arg_of_grounds hρ hq (Clause.mem_sites_app_arg ht i) (h i))
        (ih i (Clause.mem_sites_app_arg ht i)) he

/-- Every term of a relevant domain has its uninterpreted arguments in the relevant domains. -/
private theorem argumentsIn_of_mem_relevantDomains {F : List (Clause L V)} {U : FreeSymbols L}
    {a : Seeds F} {s : σ} {j : Slot F s} {g : Ground L s} (hg : g ∈ relevantDomains U a j) :
    ArgumentsIn U (relevantDomains U a) g := by
  have hD : Solution U (addedSeeds U a) (relevantDomains U a) :=
    leastDomains_solution U (addedSeeds U a)
  let D' : Domains F := fun j =>
    {g | g ∈ relevantDomains U a j ∧ ArgumentsIn U (relevantDomains U a) g}
  have hD' : Solution U (addedSeeds U a) D' := by
    refine ⟨fun j g hg => ⟨hD.seeded j hg, ?_⟩, fun k _ p y hp hy => ?_, ?_⟩
    · obtain ⟨-, -, rfl⟩ := hg
      intro t p e _ he
      obtain he | ⟨i, -⟩ := he
      · cases he
      · exact i.elim0
    · simp only [D', hD.variable_eq k p y hp hy]
    · intro k s d p f ts hp hs ρ g hρ hg
      have hρD : Allowed (relevantDomains U a) k ρ := fun s y g h => (hρ s y g h).1
      exact ⟨hD.application k p f ts hp hs ρ g hρD hg,
        hD.argumentsIn_of_grounds hρD (fun s y g h => (hρ s y g h).2) hg hs⟩
  exact (leastDomains_le hD' j hg).2

/-- Every argument of an uninterpreted function or relation symbol in a clause of the ground
instantiation `F*` lies in the relevant domain of its argument position. The clause list need not
be essentially uninterpreted; that generality is derived here.

Source: [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability
Modulo Theories* (Section 3, Proposition 1)][ge2009complete] (not read; unverified). -/
theorem mem_relevantDomains_of_mem_sites {F : List (Clause L V)} {U : FreeSymbols L} {a : Seeds F}
    {C : Clause (seededSignature L) (fun _ => Empty)} (hC : C ∈ groundInstances F U a) {s : σ}
    {p : Position L s} (hp : p.isFree U) {t : Ground L s}
    (ht : ⟨s, some p.toSeeded, t⟩ ∈ C.sites) : t ∈ relevantDomains U a (.arg p) := by
  obtain ⟨k, ρ, hρ, hC⟩ := hC
  have hD : Solution U (addedSeeds U a) (relevantDomains U a) :=
    leastDomains_solution U (addedSeeds U a)
  have hρ' : ∀ s y g, ρ s y = some g → ArgumentsIn U (relevantDomains U a) g :=
    fun s y g h => argumentsIn_of_mem_relevantDomains (hρ s y g h)
  obtain ⟨l', hl', ht⟩ := ht
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hl'
  have hn' : n < F[k].length := hC.length_eq ▸ hn
  have hA := (hC.get hn' hn).2
  have hl : F[k][n] ∈ F[k] := List.getElem_mem hn'
  simp only [List.get_eq_getElem] at hA
  generalize F[k][n] = l at hA hl
  generalize C[n] = l' at hA ht
  rcases l with ⟨b, A⟩
  rcases l' with ⟨b', A'⟩
  cases hA with
  | equal h₁ h₂ =>
    obtain ht | ht := ht
    · exact hD.argumentsIn_of_grounds hρ hρ' h₁ (q := none)
        ⟨_, hl, Or.inl (self_mem_termSites _ _)⟩ s p t hp ht
    · exact hD.argumentsIn_of_grounds hρ hρ' h₂ (q := none)
        ⟨_, hl, Or.inr (self_mem_termSites _ _)⟩ s p t hp ht
  | @rel d r ts gs h =>
    obtain ⟨i, ht⟩ := ht
    have hi : ⟨d.get i, some (.rel r i), ts i⟩ ∈ F[k].sites :=
      ⟨_, hl, i, self_mem_termSites _ _⟩
    exact mem_arg_of_site (q := .rel r i) hp (fun hq => hD.mem_arg_of_grounds hρ hq hi (h i))
      (hD.argumentsIn_of_grounds hρ hρ' (h i) hi) ht

/-! ### Agreement of the projection extension with the original interpretation -/

/-- For a projection family `π`, the projection extension `M^π` gives every closed term occurring
in a clause of the ground instantiation `F*` the value that it has in `M`. The clause list need not
be essentially uninterpreted, and `M` need not be a model of `F*`; that generality is derived here.

Source: [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability
Modulo Theories* (Section 3, Lemma 1)][ge2009complete] (not read; unverified). -/
theorem IsProjectionFamily.groundValue_projectionExtension {F : List (Clause L V)}
    {U : FreeSymbols L} {a : Seeds F} {M : Interpretation.{u, v, x} (seededSignature L)}
    {π : ∀ s, Slot F s → M.Carrier s → M.Carrier s} (hπ : IsProjectionFamily U a M π)
    {C : Clause (seededSignature L) (fun _ => Empty)} (hC : C ∈ groundInstances F U a) {s : σ}
    {q : Option (Position (seededSignature L) s)} {t : Ground L s} (ht : ⟨s, q, t⟩ ∈ C.sites) :
    groundValue (projectionExtension U M π) t = groundValue M t := by
  induction t with
  | free e => exact e.elim
  | bound i => nomatch i
  | @app d s f ts ih =>
    have ih' (i : Fin d.length) := ih i (Clause.mem_sites_app_arg ht i)
    cases f with
    | fresh hd h => exact congrArg (M.function _) (funext ih')
    | original f =>
      by_cases hf : U.function f
      · refine (projectionExtension_function M π hf _).trans (congrArg (M.function _) ?_)
        funext i
        exact (congrArg _ (ih' i)).trans (hπ.apply_groundValue _ _ hf
          (mem_relevantDomains_of_mem_sites hC (p := .func f i) hf (Clause.mem_sites_app_arg ht i)))
      · exact (projectionExtension_function_of_not M π hf _).trans
          (congrArg (M.function _) (funext ih'))

/-- Suppose that an assignment `v` gives each variable occurring in clause `k` the value in `M` of
a term in the relevant domain of that variable. Then one grounding allowed by the relevant domains
at clause `k` turns every term `t` occurring in clause `k` into a closed term whose value in `M` is
the value of `t` under `v`. -/
theorem exists_grounding_termValue {F : List (Clause L V)} {U : FreeSymbols L} {a : Seeds F}
    (M : Interpretation.{u, v, x} (seededSignature L)) (k : Fin F.length)
    (v : ∀ s, V s → M.Carrier s)
    (hv : ∀ s (y : V s), (Slot.var k y).Active U →
      v s y ∈ groundValue M '' relevantDomains U a (.var k y)) :
    ∃ ρ : Grounding L V, Allowed (relevantDomains U a) k ρ ∧
      ∀ s q (t : Term L V [] s), ⟨s, q, t⟩ ∈ F[k].sites →
        ∃ g, Grounds ρ t g ∧ groundValue M g = termValue M v t := by
  classical
  choose g hg hgv using hv
  refine ⟨fun s y => if h : (Slot.var k y).Active U then some (g s y h) else none, ?_, ?_⟩
  · intro s y e he
    obtain ⟨hy, he⟩ := Option.dite_none_right_eq_some.mp he
    exact Option.some.inj he ▸ hg s y hy
  · intro s q t ht
    induction t with
    | free y => exact ⟨_, .var (dite_eq_left ⟨_, ht⟩), hgv _ _ _⟩
    | bound i => nomatch i
    | app f ts ih =>
      choose gs hgs hgsv using fun i => ih i _ (Clause.mem_sites_app_arg ht i)
      exact ⟨_, .app hgs, congrArg (M.function _) (funext hgsv)⟩

/-- Let `F` be essentially uninterpreted and `π` a projection family for `M`. For every assignment
`v` and every term `t` occurring in clause `k` that is not a variable, the value of `t` in the
projection extension `M^π` under `v` is its value in `M` under the assignment that sends each
variable `y` to the projection of `v y` at the slot of `y` in clause `k`. The interpretation `M`
need not be a model of `F*`; that generality is derived here.

Source: [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability
Modulo Theories* (Section 3, Lemma 2)][ge2009complete] (not read; unverified). -/
theorem IsProjectionFamily.termValue_projectionExtension {F : List (Clause L V)}
    {U : FreeSymbols L} {a : Seeds F} {M : Interpretation.{u, v, x} (seededSignature L)}
    {π : ∀ s, Slot F s → M.Carrier s → M.Carrier s} (hπ : IsProjectionFamily U a M π)
    (hF : IsEssentiallyUninterpreted U F) {k : Fin F.length} {s : σ} {q : Option (Position L s)}
    {t : Term L V [] s} (ht : ⟨s, q, t⟩ ∈ F[k].sites) (hvar : ∀ y, t ≠ .free y)
    (v : ∀ s, V s → M.Carrier s) :
    termValue (projectionExtension U M π) v t =
      termValue M (fun s y => π s (.var k y) (v s y)) t := by
  obtain ⟨ρ, hρ, hρv⟩ := exists_grounding_termValue (a := a) M k
    (fun s y => π s (.var k y) (v s y)) (fun s y hy => hπ.mem_image _ _ hy)
  induction t with
  | free y => exact (hvar y rfl).elim
  | bound i => nomatch i
  | @app d s f ts ih =>
    have hi (i : Fin d.length) := Clause.mem_sites_app_arg ht i
    by_cases hf : U.function f
    · refine (projectionExtension_function M π hf _).trans (congrArg (M.function _) ?_)
      funext i
      by_cases hy : ∃ y, ts i = .free y
      · obtain ⟨y, hy⟩ := hy
        have hs := hi i
        rw [hy] at hs
        rw [hy]
        exact (congrFun (hπ.variable_eq k (.func f i) y hf hs) _).symm
      · obtain ⟨g, hg, hgv⟩ := hρv _ _ _ (hi i)
        refine (congrArg _ (ih i (hi i) (fun y h => hy ⟨y, h⟩))).trans ?_
        have hg' : g ∈ relevantDomains U a (.arg (.func f i)) :=
          (leastDomains_solution U (addedSeeds U a)).mem_arg_of_grounds hρ
            (p := .func f i) hf (hi i) hg
        refine (congrArg _ hgv.symm).trans ?_
        exact (hπ.apply_groundValue (.arg (.func f i)) g hf hg').trans hgv
    · refine (projectionExtension_function_of_not M π hf _).trans (congrArg (M.function _) ?_)
      funext i
      refine ih i (hi i) (fun y hy => ?_)
      have hs := hi i
      rw [hy] at hs
      obtain ⟨p, hp, hfree⟩ := hF _ (List.getElem_mem k.isLt) y _ hs
      cases hp
      exact hf hfree

/-- **Projection models agree with models of the instantiation.** Let `F` be an essentially
uninterpreted finite list of clauses, with uninterpreted symbols `U` and seed choice `a`, let `F*`
be its ground instantiation by the relevant domains, let `M` be an interpretation of the signature
extended by the seed constants, and let `π` be a projection family for `M`
(`IsProjectionFamily`). Write `M^π` for the projection extension of `M` by `π`
(`projectionExtension`). Then:

1. every argument, in a clause of `F*`, of an uninterpreted function or relation symbol at the
   position `p` lies in the relevant domain of `p`;
2. `M^π⟦t⟧ = M⟦t⟧` for every closed term `t` occurring in a clause of `F*`;
3. for every term `t` occurring in a clause `C_k` of `F` that is not a variable, and every
   assignment `v` of values of `M` to the variables, `M^π⟦t⟧` under `v` equals `M⟦t⟧` under the
   assignment sending each variable `y` to `π (var k y) (v y)`.

`M` is any interpretation, in particular any model of `F*` modulo a background theory for the
interpreted symbols; that generality is derived here. A projection family always exists
(`exists_isProjectionFamily`), and `M^π` has the carriers and the interpreted symbols of `M`
(`projectionExtension_function_of_not`, `projectionExtension_relMap_of_not`).

Source: [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability
Modulo Theories* (Section 3, Proposition 1, Lemma 1 and Lemma 2)][ge2009complete] (not read;
unverified). -/
theorem projectionExtension_agrees {F : List (Clause L V)} {U : FreeSymbols L}
    (hF : IsEssentiallyUninterpreted U F) (a : Seeds F)
    (M : Interpretation.{u, v, x} (seededSignature L))
    (π : ∀ s, Slot F s → M.Carrier s → M.Carrier s) (hπ : IsProjectionFamily U a M π) :
    (∀ C ∈ groundInstances F U a, ∀ s (p : Position L s) (t : Ground L s), p.isFree U →
      ⟨s, some p.toSeeded, t⟩ ∈ C.sites → t ∈ relevantDomains U a (.arg p)) ∧
    (∀ C ∈ groundInstances F U a, ∀ s q (t : Ground L s), ⟨s, q, t⟩ ∈ C.sites →
      groundValue (projectionExtension U M π) t = groundValue M t) ∧
    (∀ (k : Fin F.length) s q (t : Term L V [] s), ⟨s, q, t⟩ ∈ F[k].sites →
      (∀ y, t ≠ .free y) → ∀ v : ∀ s, V s → M.Carrier s,
        termValue (projectionExtension U M π) v t =
          termValue M (fun s y => π s (.var k y) (v s y)) t) :=
  ⟨fun _ hC _ _ _ hp ht => mem_relevantDomains_of_mem_sites hC hp ht,
    fun _ hC _ _ _ ht => hπ.groundValue_projectionExtension hC ht,
    fun _ _ _ _ ht hvar v => hπ.termValue_projectionExtension hF ht hvar v⟩

end Cslib.Logic.EssentiallyUninterpreted
