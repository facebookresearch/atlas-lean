/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Oracle
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.ZMod.Basic

/-!
# Generic group oracle with labelings

A cyclic group of order `q` is written in exponent coordinates: `β : ZMod q` stands for the `β`-th
power of a fixed generator, so the group law is addition. The oracle holds one labeling, an
injection `L : ZMod q ↪ S` into a finite type `S` of labels with `q ≤ |S|`, drawn uniformly at
random. An algorithm sees labels only and asks two kinds of queries (`Request`):

* a labeling query `β` is answered with `L β`;
* a group-operation query `(ℓ₁, ℓ₂, κ₁, κ₂)` is answered with `L (κ₁ * β₁ + κ₂ * β₂)` when
  `ℓ₁ = L β₁` and `ℓ₂ = L β₂`, and is rejected when `ℓ₁` or `ℓ₂` is outside the image of `L`.

The cost of a run is its number of group-operation queries (`groupOpCount`). The model as a whole,
with the labeling drawn at random, is `experiment`.

`CSLibExt.Crypto.Framework.GenericGroup` fixes a permutation of `ZMod q` as its encoding, and
`CSLibExt.Crypto.Framework.GenericGroup.RandomEncoding` draws an injection into bit strings; in
both, a query names its operands by their position among the labels obtained so far. Here a query
carries the labels themselves, so an algorithm may submit any element of `S`, including one that
labels no group element.

## References

* V. Shoup, *Lower Bounds for Discrete Logarithms and Related Problems*, EUROCRYPT 1997, LNCS 1233,
  1997 (not read; unverified)
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
  2023][boneh2023cryptography] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Crypto.Framework.GenericGroup.LabelingOracle

open Cslib.Probability.PMF (uniformOfFintype)

variable {q : ℕ} {S ι α : Type*}

/-- **Queries to the generic group oracle.** For a cyclic group of order `q`, written as `ZMod q`,
and a type `S` of labels, a query is either a labeling query, which carries an exponent
`β : ZMod q`, or a group-operation query, which carries two labels `ℓ₁ ℓ₂ : S` and two coefficients
`κ₁ κ₂ : ZMod q`. The labels of a group-operation query are arbitrary elements of `S`: they need
not label a group element. -/
inductive Request (q : ℕ) (S : Type*) where
  /-- Ask for the label of the exponent `β`. -/
  | label (β : ZMod q)
  /-- Ask for the label of `κ₁ * β₁ + κ₂ * β₂`, where `ℓ₁` labels `β₁` and `ℓ₂` labels `β₂`. -/
  | combine (ℓ₁ ℓ₂ : S) (κ₁ κ₂ : ZMod q)

/-- Whether a query is a group-operation query: `true` on `Request.combine`, and `false` on
`Request.label`. -/
def Request.isGroupOp : Request q S → Bool
  | .label _ => false
  | .combine _ _ _ _ => true

/-- **Answers of the generic group oracle.** Let the oracle hold the labeling `L`, an injection of
`ZMod q` into the type `S` of labels. It answers the labeling query `β` with `L β`. It answers the
group-operation query `(ℓ₁, ℓ₂, κ₁, κ₂)` with `L (κ₁ * β₁ + κ₂ * β₂)` when `ℓ₁ = L β₁` and
`ℓ₂ = L β₂`; the exponents `β₁` and `β₂` are unique because `L` is injective. It rejects the query,
with the answer `none`, when `ℓ₁` or `ℓ₂` is outside the image of `L`
(`respond_combine_eq_none_iff`). -/
noncomputable def respond (L : ZMod q ↪ S) : Request q S → Option S
  | .label β => some (L β)
  | .combine ℓ₁ ℓ₂ κ₁ κ₂ => Option.map₂ (fun β₁ β₂ => L (κ₁ * β₁ + κ₂ * β₂))
      (Function.partialInv L ℓ₁) (Function.partialInv L ℓ₂)

@[simp] theorem respond_label (L : ZMod q ↪ S) (β : ZMod q) :
    respond L (.label β) = some (L β) := rfl

/-- For an injective labeling `L : ZMod q ↪ S`, the group-operation query with the labels of
`β₁ β₂ : ZMod q` and the coefficients `κ₁ κ₂ : ZMod q` is answered with the label of
`κ₁ * β₁ + κ₂ * β₂`. -/
@[simp] theorem respond_combine (L : ZMod q ↪ S) (β₁ β₂ κ₁ κ₂ : ZMod q) :
    respond L (.combine (L β₁) (L β₂) κ₁ κ₂) = some (L (κ₁ * β₁ + κ₂ * β₂)) := by
  simp [respond, Function.partialInv_left L.injective]

/-- For an injective labeling `L : ZMod q ↪ S`, a group-operation query with labels `ℓ₁ ℓ₂ : S` is
rejected exactly when `ℓ₁` or `ℓ₂` is outside the image of `L`, whatever its coefficients
`κ₁ κ₂ : ZMod q`. -/
theorem respond_combine_eq_none_iff (L : ZMod q ↪ S) (ℓ₁ ℓ₂ : S) (κ₁ κ₂ : ZMod q) :
    respond L (.combine ℓ₁ ℓ₂ κ₁ κ₂) = none ↔ ℓ₁ ∉ Set.range L ∨ ℓ₂ ∉ Set.range L := by
  have hnone (ℓ : S) : Function.partialInv L ℓ = none ↔ ℓ ∉ Set.range L := by
    simp only [Option.eq_none_iff_forall_ne_some, ne_eq, L.injective.isPartialInv _ ℓ,
      Set.mem_range, not_exists]
  simp only [respond, Option.map₂_eq_none_iff, hnone]

/-- **Generic algorithms, for fixed coins.** A generic algorithm for a cyclic group of order `q`
with labels in `S` receives the labels of its input group elements, a family indexed by `ι`, and
then queries the oracle adaptively before it stops with an output in `α`. A rejected query is
answered with `none`, and the algorithm goes on. Neither the labeling nor an exponent behind a
label is an argument, so the algorithm reaches group elements only through labels and the oracle.
Computation on labels, such as comparing them, is unrestricted. -/
abbrev Algorithm (q : ℕ) (S ι α : Type*) := (ι → S) → OracleComp (Request q S) (Option S) α

/-- **Cost of a run.** The number of group-operation queries that the oracle computation `c` asks
when the oracle holds the labeling `L : ZMod q ↪ S`. Rejected group-operation queries are counted;
labeling queries are not. -/
noncomputable def groupOpCount (L : ZMod q ↪ S) (c : OracleComp (Request q S) (Option S) α) : ℕ :=
  (c.queries (respond L)).countP Request.isGroupOp

theorem groupOpCount_done (L : ZMod q ↪ S) (a : α) :
    groupOpCount L (OracleComp.done a) = 0 := rfl

theorem groupOpCount_query_label (L : ZMod q ↪ S) (β : ZMod q)
    (k : Option S → OracleComp (Request q S) (Option S) α) :
    groupOpCount L (OracleComp.query (.label β) k) = groupOpCount L (k (some (L β))) := rfl

theorem groupOpCount_query_combine (L : ZMod q ↪ S) (ℓ₁ ℓ₂ : S) (κ₁ κ₂ : ZMod q)
    (k : Option S → OracleComp (Request q S) (Option S) α) :
    groupOpCount L (OracleComp.query (.combine ℓ₁ ℓ₂ κ₁ κ₂) k) =
      groupOpCount L (k (respond L (.combine ℓ₁ ℓ₂ κ₁ κ₂))) + 1 :=
  List.countP_cons_of_pos rfl

/-- **Uniformly random labeling.** Let `q` be nonzero and let `S` be a finite type of labels with
`q ≤ |S|`, so that an injection of `ZMod q` into `S` exists. This is the uniform distribution on
all injections `ZMod q ↪ S`. -/
noncomputable def randomLabeling [NeZero q] [Fintype S] (hS : q ≤ Fintype.card S) :
    PMF (ZMod q ↪ S) := by
  classical
  haveI : Nonempty (ZMod q ↪ S) :=
    Function.Embedding.nonempty_of_card_le (by rwa [ZMod.card])
  exact uniformOfFintype (ZMod q ↪ S)

/-- Let `q` be nonzero and let `S` be finite with `q ≤ |S|`. Under `randomLabeling` each labeling
`L : ZMod q ↪ S` has probability `1 / (|S| * (|S| - 1) * ⋯ * (|S| - q + 1))`, the reciprocal of the
number of injections. -/
theorem randomLabeling_apply [NeZero q] [Fintype S] (hS : q ≤ Fintype.card S) (L : ZMod q ↪ S) :
    randomLabeling hS L = ((Fintype.card S).descFactorial q : ENNReal)⁻¹ := by
  classical
  simp [randomLabeling, Fintype.card_embedding_eq, ZMod.card]

/-- **Generic group oracle with labelings.** Let `q ≠ 0` be the order of a cyclic group, written in
exponent coordinates as `ZMod q`, and let `S` be a finite type of labels with `q ≤ |S|`. The oracle
draws a labeling `L : ZMod q ↪ S` uniformly from all injections and holds it for the whole run. It
answers a labeling query `β` with `L β`, and a group-operation query `(ℓ₁, ℓ₂, κ₁, κ₂)` with
`L (κ₁ * β₁ + κ₂ * β₂)` when `ℓ₁ = L β₁` and `ℓ₂ = L β₂`; it rejects a group-operation query in
which `ℓ₁` or `ℓ₂` is outside the image of `L` (`respond`).

The generic algorithm `A` draws its coins `r` from an arbitrary law `coins`, independently of `L`.
It receives the labels `L (x i)` of the input exponents `x i`, a family indexed by `ι` that may be
empty, and otherwise reaches group elements only by querying the oracle (`Algorithm`). The value is
the joint distribution of the labeling, the output of `A` and the cost of the run, which is the
number of group-operation queries asked, rejected ones included; labeling queries, coins and
computation on labels are free. The input exponents `x` are fixed: for a random instance, draw `x`
first and then use this distribution at the value drawn.

Source: V. Shoup, *Lower Bounds for Discrete Logarithms and Related Problems*, EUROCRYPT 1997,
LNCS 1233, 1997 (not read; unverified); [D. Boneh and V. Shoup, *A Graduate Course in Applied
Cryptography*, version 0.6, 2023][boneh2023cryptography] (not read; unverified). -/
noncomputable def experiment [NeZero q] [Fintype S] (hS : q ≤ Fintype.card S) {R : Type*}
    (coins : PMF R) (A : R → Algorithm q S ι α) (x : ι → ZMod q) : PMF ((ZMod q ↪ S) × α × ℕ) :=
  (randomLabeling hS).bind fun L => coins.map fun r =>
    let c := A r fun i => L (x i)
    (L, c.run (respond L), groupOpCount L c)

/-- Let `q` be nonzero and let `S` be finite with `q ≤ |S|`. For every law `coins` of the coins,
every generic algorithm `A` and every family `x` of input exponents, the labeling in the outcome of
`experiment` is uniformly distributed on the injections of `ZMod q` into `S`. -/
theorem experiment_map_fst [NeZero q] [Fintype S] (hS : q ≤ Fintype.card S) {R : Type*}
    (coins : PMF R) (A : R → Algorithm q S ι α) (x : ι → ZMod q) :
    (experiment hS coins A x).map Prod.fst = randomLabeling hS := by
  have hmap (L : ZMod q ↪ S) : coins.map (fun _ => L) = PMF.pure L := PMF.map_const coins L
  simp only [experiment, PMF.map_bind, PMF.map_comp, Function.comp_def, hmap, PMF.bind_pure]

end Cslib.Crypto.Framework.GenericGroup.LabelingOracle
