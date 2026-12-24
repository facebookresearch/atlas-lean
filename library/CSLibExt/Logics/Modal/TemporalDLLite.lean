/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Defs

/-!
# The temporal description logic `T_US DL-Lite^N_bool`

The language has object names `aᵢ`, concept names `Aᵢ`, local role names `Pᵢ` and rigid role
names `Gᵢ`, indexed by `i : ℕ`. Roles are role names and their inverses, basic concepts are `⊥`,
concept names and number restrictions `≥ q R` with `q ≥ 1`, and concepts are built from basic
concepts by negation, intersection and the strict temporal operators until `U` and since `S`.
An interpretation fixes one domain for all integer moments of time, interprets the object names
injectively and keeps every rigid role the same at all moments.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Logic.Modal.TemporalDLLite

universe u

/-- Role names `S ::= Pᵢ | Gᵢ`: the local role names `Pᵢ` and the rigid role names `Gᵢ`, for
`i : ℕ`.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
inductive RoleName where
  /-- The local role name `Pᵢ`. -/
  | localName (i : ℕ)
  /-- The rigid role name `Gᵢ`. -/
  | rigidName (i : ℕ)

/-- Roles `R ::= S | S⁻`: a role name `S` or its inverse `S⁻`.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
inductive Role where
  /-- The role name `S` used as a role. -/
  | name (S : RoleName)
  /-- The inverse `S⁻` of the role name `S`. -/
  | inv (S : RoleName)

/-- Basic concepts `B ::= ⊥ | Aᵢ | ≥ q R`, where `q ≥ 1` is a natural number (an element of
`ℕ+`).

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
inductive BasicConcept where
  /-- The empty concept `⊥`. -/
  | bot
  /-- The concept name `Aᵢ`. -/
  | conceptName (i : ℕ)
  /-- The number restriction `≥ q R`. -/
  | atLeast (q : ℕ+) (R : Role)

/-- Concepts `C ::= B | ¬C | C₁ ⊓ C₂ | C₁ U C₂ | C₁ S C₂`.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
inductive Concept where
  /-- The basic concept `B` used as a concept. -/
  | basic (B : BasicConcept)
  /-- The negation `¬C`. -/
  | neg (C : Concept)
  /-- The intersection `C₁ ⊓ C₂`. -/
  | inter (C₁ C₂ : Concept)
  /-- The until concept `C₁ U C₂`. -/
  | «until» (C₁ C₂ : Concept)
  /-- The since concept `C₁ S C₂`. -/
  | since (C₁ C₂ : Concept)

/-- An interpretation over the domain `Δ` gives, for each moment `n : ℤ`, the sets
`Aᵢ^{I(n)} ⊆ Δ` and the relations `Pᵢ^{I(n)}, Gᵢ^{I(n)} ⊆ Δ × Δ`, together with an element
`aᵢ^I ∈ Δ` for each object name, the same at all moments. The object names are interpreted
injectively (the unique name assumption, `aᵢ^I ≠ aⱼ^I` for `i ≠ j`), and each rigid role name
denotes the same relation at all moments.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
structure Interpretation (Δ : Type u) where
  /-- The element `aᵢ^I` denoted by the object name `aᵢ`. -/
  object : ℕ → Δ
  /-- The unique name assumption. -/
  object_injective : Function.Injective object
  /-- The set `Aᵢ^{I(n)}` denoted by the concept name `Aᵢ` at moment `n`. -/
  conceptName : ℤ → ℕ → Set Δ
  /-- The relation `Pᵢ^{I(n)}` denoted by the local role name `Pᵢ` at moment `n`. -/
  localRole : ℤ → ℕ → Set (Δ × Δ)
  /-- The relation `Gᵢ^{I(n)}` denoted by the rigid role name `Gᵢ` at moment `n`. -/
  rigidRole : ℤ → ℕ → Set (Δ × Δ)
  /-- Rigid role names denote the same relation at all moments: `Gᵢ^{I(n)} = Gᵢ^{I(m)}`. -/
  rigidRole_eq (i : ℕ) (n m : ℤ) : rigidRole n i = rigidRole m i

variable {Δ : Type u}

/-- The relation `S^{I(n)}` denoted by the role name `S` at moment `n`: `Pᵢ^{I(n)}` for a local
role name and `Gᵢ^{I(n)}` for a rigid one.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
def RoleName.interp (I : Interpretation Δ) (n : ℤ) : RoleName → Set (Δ × Δ)
  | .localName i => I.localRole n i
  | .rigidName i => I.rigidRole n i

/-- The relation `R^{I(n)}` denoted by the role `R` at moment `n`, with
`(S⁻)^{I(n)} = {(y, x) | (x, y) ∈ S^{I(n)}}`.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
def Role.interp (I : Interpretation Δ) (n : ℤ) : Role → Set (Δ × Δ)
  | .name S => S.interp I n
  | .inv S => {p | (p.2, p.1) ∈ S.interp I n}

/-- The set `B^{I(n)}` denoted by the basic concept `B` at moment `n`: `⊥^{I(n)} = ∅`, the
concept name `Aᵢ` denotes `Aᵢ^{I(n)}`, and `(≥ q R)^{I(n)}` is the set of `x` such that
`♯{y | (x, y) ∈ R^{I(n)}} ≥ q`. The cardinality `♯` is `Set.encard`, valued in `ℕ∞`, so an
element with infinitely many `R`-successors belongs to `≥ q R` for every `q`.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
def BasicConcept.interp (I : Interpretation Δ) (n : ℤ) : BasicConcept → Set Δ
  | .bot => ∅
  | .conceptName i => I.conceptName n i
  | .atLeast q R => {x | ((q : ℕ) : ℕ∞) ≤ {y | (x, y) ∈ R.interp I n}.encard}

/-- **The temporal description logic `T_US DL-Lite^N_bool`.** The concept `C` denotes the set
`C^{I(n)} ⊆ Δ` at each moment `n : ℤ` of an interpretation `I` with domain `Δ`. A basic concept
denotes `B^{I(n)}` (`BasicConcept.interp`), and

* `(¬C)^{I(n)} = Δ \ C^{I(n)}` and `(C₁ ⊓ C₂)^{I(n)} = C₁^{I(n)} ∩ C₂^{I(n)}`;
* `(C₁ U C₂)^{I(n)} = ⋃_{k > n} (C₂^{I(k)} ∩ ⋂_{n < m < k} C₁^{I(m)})`;
* `(C₁ S C₂)^{I(n)} = ⋃_{k < n} (C₂^{I(k)} ∩ ⋂_{n > m > k} C₁^{I(m)})`.

Until and since are strict: the moment `k` differs from the current moment `n`. When `k` is
`n + 1` or `n - 1`, no moment lies strictly between `n` and `k`, and the intersection is all of
`Δ`.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580: the syntax
of roles, basic concepts and concepts, interpretations with a constant domain, rigid roles and
the unique name assumption, and the interpretation of the role and concept constructs. -/
def Concept.interp (I : Interpretation Δ) : Concept → ℤ → Set Δ
  | .basic B, n => B.interp I n
  | .neg C, n => (C.interp I n)ᶜ
  | .inter C₁ C₂, n => C₁.interp I n ∩ C₂.interp I n
  | .until C₁ C₂, n => ⋃ k > n, (C₂.interp I k ∩ ⋂ m ∈ Set.Ioo n k, C₁.interp I m)
  | .since C₁ C₂, n => ⋃ k < n, (C₂.interp I k ∩ ⋂ m ∈ Set.Ioo k n, C₁.interp I m)

namespace Concept

/-- The abbreviation `⊤ = ¬⊥`.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
def top : Concept := neg (basic .bot)

/-- The abbreviation `◇_F C = ¬⊥ U C`, some time in the future.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
def sometimeFuture (C : Concept) : Concept := .until top C

/-- The abbreviation `□_F C = ¬◇_F ¬C`, always in the future.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
def alwaysFuture (C : Concept) : Concept := neg (sometimeFuture (neg C))

/-- The abbreviation `○_F C = ⊥ U C`, next time.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
def nextTime (C : Concept) : Concept := .until (basic .bot) C

/-- The abbreviation `◇_P C = ¬⊥ S C`, some time in the past.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. The source names
`◇_P` and says that it is expressible by until and since; this expansion, that of `◇_F` with since
in place of until, is derived here. -/
def sometimePast (C : Concept) : Concept := since top C

/-- The abbreviation `□_P C = ¬◇_P ¬C`, always in the past.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. The source names
`□_P` as the dual of `◇_P`. -/
def alwaysPast (C : Concept) : Concept := neg (sometimePast (neg C))

/-- The abbreviation `○_P C = ⊥ S C`, previous time.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. The source names
`○_P` and says that it is expressible by until and since; this expansion, that of `○_F` with since
in place of until, is derived here. -/
def previousTime (C : Concept) : Concept := since (basic .bot) C

/-- The abbreviation `◇* C = ◇_F ◇_P C`, some time.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
def sometime (C : Concept) : Concept := sometimeFuture (sometimePast C)

/-- The abbreviation `□* C = □_F □_P C`, always.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. -/
def always (C : Concept) : Concept := alwaysFuture (alwaysPast C)

/-- The abbreviation `C₁ ⊔ C₂ = ¬(¬C₁ ⊓ ¬C₂)`.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. The source lists
`C₁ ⊔ C₂` among its standard abbreviations without spelling it out; the usual expansion is used
here. -/
def union (C₁ C₂ : Concept) : Concept := neg (inter (neg C₁) (neg C₂))

/-- The abbreviation `∃R = ≥ 1 R`.

Source: A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, “Past and future of
DL-Lite”, AAAI 2010, pp. 243–248, p. 245, https://doi.org/10.1609/aaai.v24i1.7580. The source lists
`∃R` among its standard abbreviations without spelling it out; the usual expansion is used here. -/
def existsRole (R : Role) : Concept := basic (.atLeast 1 R)

end Concept

end Cslib.Logic.Modal.TemporalDLLite
