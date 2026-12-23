/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TypedCherryStrongLaw.Weights
public import Domains.Biology.Phylogenetics.TypedCherryStrongLaw.SplitNoise
public import Mathlib.Data.Tree.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ranked binary splits and their observations

The split-law interface specifies how a leaf is selected and replaced and how the resulting
binary tree is observed; it assumes no asymptotic limit or fluctuation theorem.
-/

@[expose] public section

namespace WantedExt.Biology.TypedCherryStrongLawWanted

namespace RankedTree

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix

/-- The rank selected by the uniform coordinate, clipped at the last leaf. -/
noncomputable def leafIndex (m : ℕ) (u : unitInterval) : ℕ :=
  min ⌊(u : ℝ) * m⌋₊ (m - 1)

/-- The types of leaves in their rank order. -/
abbrev LeafList := List (Fin 2)
/-- The independent leaf-rank and propagation draws for a split. -/
abbrev Square := unitInterval × unitInterval
/-- A propagation weight for each parent type and unordered child pair. -/
abbrev Propagation := Fin 2 → Sym2 (Fin 2) → ℝ

/-- The real-valued number of type-zero leaves in a list. -/
abbrev zeros (L : LeafList) : ℝ := (L.count 0 : ℝ)
/-- The expected number of type-zero children of a parent with the given type. -/
def childrenMean (q : Propagation) (i : Fin 2) := 2 * q i s(0, 0) + q i s(0, 1)

/-- A binary tree carrying one of two types at each nonempty node. -/
abbrev Tree₂ := BinaryTree (Fin 2)
/-- A single typed leaf, represented by a node with two empty children. -/
abbrev leaf (j : Fin 2) : Tree₂ := .node j .nil .nil

/-- The root type if the tree consists of a single leaf, and `none` otherwise. -/
def tip : Tree₂ → Option (Fin 2)
  | .node j .nil .nil => some j
  | _ => none

/-- A nonempty tree whose branches each have two full child trees. -/
inductive Full : Tree₂ → Prop
  | leaf (i) : Full (leaf i)
  | fork {l r} (i) : Full l → Full r → Full (.node i l r)

/-- A real score for a parent and its ordered pair of leaf children. -/
abbrev CherryPay := Fin 2 → Fin 2 → Fin 2 → ℝ
/-- A real score for a parent and its unique leaf child. -/
abbrev PendantPay := Fin 2 → Fin 2 → ℝ

/-- The local score from the leaf children immediately below a branch. -/
def forkPay (f : CherryPay) (g : PendantPay) (i : Fin 2) :
    Option (Fin 2) → Option (Fin 2) → ℝ
  | some a, some b => f i a b
  | some a, none | none, some a => g i a
  | none, none => 0

/-- Sum the local cherry and pendant scores over a binary tree. -/
def score (f : CherryPay) (g : PendantPay) : Tree₂ → ℝ
  | .nil => 0
  | .node i l r => forkPay f g i (tip l) (tip r) + score f g l + score f g r

/-- The unit score for a specified cherry type. -/
def cherryAt (i : Fin 2) (s : Sym2 (Fin 2)) : CherryPay :=
  fun u a b => if u = i ∧ s(a, b) = s then 1 else 0

/-- The unit score for a specified pendant type. -/
def pendantAt (i j : Fin 2) : PendantPay := fun u a => if u = i ∧ a = j then 1 else 0

/-- Deterministic split at the noise-selected rank, parameterized by the leaf enumeration
and rank replacement operations. -/
noncomputable def splitAtNoise (leaves : Tree₂ → LeafList)
    (split : Tree₂ → ℕ → Fin 2 → Fin 2 → Tree₂) (q : Propagation) (T : Tree₂) (z : Square) :=
  let k := leafIndex (leaves T).length z.1
  let ab := splitChildren q z.2 ((leaves T).getD k 0)
  split T k ab.1 ab.2

/-- Local observation and sampling laws for full two-type binary trees. The score identities
count cherries and pendants; `equilibrium` gives the candidate vector, not a limit theorem. -/
class Model {leafTypes : outParam (Tree₂ → LeafList)} where
  /-- Replace the leaf at the given zero-based rank with a branch bearing the two child types. -/
  branchAt : Tree₂ → ℕ → Fin 2 → Fin 2 → Tree₂
  /-- Count cherries with the given parent type and unordered pair of leaf types. -/
  cherryCount : Tree₂ → Fin 2 → Sym2 (Fin 2) → ℕ
  /-- Count leaves of the given type and parent type whose sibling is not a leaf. -/
  pendantCount : Tree₂ → Fin 2 → Fin 2 → ℕ
  /-- The candidate vector of six cherry and four pendant counts per leaf for a propagation law. -/
  countLimit : Propagation → EuclideanSpace ℝ ((Fin 2 × Sym2 (Fin 2)) ⊕ (Fin 2 × Fin 2))
  tip_types (i) : leafTypes (leaf i) = [i]
  fork_types (i l r) : Full l → leafTypes (.node i l r) = leafTypes l ++ leafTypes r
  tip_split (i a b) : branchAt (leaf i) 0 a b = .node i (leaf a) (leaf b)
  tip_skip (i k a b) : branchAt (leaf i) (k + 1) a b = leaf i
  fork_split (i l r k a b) : Full l → branchAt (.node i l r) k a b =
    if k < (leafTypes l).length then .node i (branchAt l k a b) r
    else .node i l (branchAt r (k - (leafTypes l).length) a b)
  cherry_observation (T i s) : score (cherryAt i s) 0 T = (cherryCount T i s : ℝ)
  pendant_observation (T i j) : score 0 (pendantAt i j) T = (pendantCount T i j : ℝ)
  equilibrium (q) : countLimit q =
    let c₁ := 2 * q 0 s(0, 0) + q 0 s(0, 1)
    let c₂ := 2 * q 1 s(0, 0) + q 1 s(0, 1)
    WithLp.toLp 2 (Sum.elim
      (fun c => (if c.1 = 0 then q 0 c.2 * c₂ else q 1 c.2 * (2 - c₁)) / (3 * (2 - c₁ + c₂)))
      (fun p => (if p.1 = 0 then (if p.2 = 0 then c₁ * c₂ else (2 - c₁) * c₂)
        else (if p.2 = 0 then (2 - c₁) * c₂ else (2 - c₁) * (2 - c₂))) / (6 * (2 - c₁ + c₂))))
  leaf_stats (q : Propagation) (T : Tree₂) (h : 0 < (leafTypes T).length) :
    (∀ z, (leafTypes (splitAtNoise leafTypes branchAt q T z)).length = (leafTypes T).length + 1 ∧
      |((leafTypes (splitAtNoise leafTypes branchAt q T z)).count 0 : ℝ) -
        (leafTypes T).count 0| ≤ 2) ∧
    ((∀ i s, 0 ≤ q i s) → (∀ i, ∑ s, q i s = 1) →
      (∫ z : Square, ((leafTypes (splitAtNoise leafTypes branchAt q T z)).count 0 : ℝ) -
        (leafTypes T).count 0) = childrenMean q 1 +
          (childrenMean q 0 - childrenMean q 1 - 1) * (leafTypes T).count 0 / (leafTypes T).length)

export Model (branchAt cherryCount pendantCount countLimit)

variable {leafTypes : Tree₂ → LeafList} [m : @Model leafTypes]

/-- The ten observed counts in a ranked tree. -/
noncomputable def countVector (T : Tree₂) :
    EuclideanSpace ℝ ((Fin 2 × Sym2 (Fin 2)) ⊕ (Fin 2 × Fin 2)) :=
  WithLp.toLp 2 (Sum.elim (fun c => (cherryCount T c.1 c.2 : ℝ))
    (fun p => (pendantCount T p.1 p.2 : ℝ)))

/-- Replace the leaf at rank `k` using the specified child types for its type. -/
noncomputable def splitWith (d : Fin 2 → Fin 2 × Fin 2) (T : Tree₂) (k : ℕ) : Tree₂ :=
  let ab := d ((leafTypes T).getD k 0)
  branchAt T k ab.1 ab.2

/-- The pair of children selected by the propagation coordinate. -/
noncomputable abbrev kids := splitChildren

/-- One split of the ranked tree driven by a point of the unit square. -/
noncomputable def fresh (q : Propagation) (T : Tree₂) (z : Square) :=
  splitWith (kids q z.2) T (leafIndex (leafTypes T).length z.1)

/-- Iterate ranked splits from one leaf using the supplied sequence of noise points. -/
noncomputable def grow {Ω : Type*} (q : Propagation) (i : Fin 2) (W : ℕ → Ω → Square) :
    ℕ → Ω → Tree₂
  | 0, _ | 1, _ => leaf i
  | n + 2, ω => fresh q (grow q i W (n + 1) ω) (W (n + 1) ω)

end RankedTree
end WantedExt.Biology.TypedCherryStrongLawWanted
