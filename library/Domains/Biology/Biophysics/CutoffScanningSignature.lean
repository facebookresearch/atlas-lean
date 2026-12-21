/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Topology.TDA.RipsCech

/-!
# Cutoff-scanning distance signature of a mutation site

The signature has three blocks. For each sampled cutoff `δ` and unordered pair of scan classes,
count the matching pairs of distinct wild-type atoms at distance `≤ δ` inside the selected site.
For each pharmacophore class, subtract its wild-type residue count from its mutant residue count.
The source counts whole residues; the same formula can be restricted to specified atom sets,
such as their side chains. Only the first block uses positions, and its labels can differ from
the pharmacophore labels. The finite scan need not determine individual distances.

`mutationSignature` appends one real coordinate per supplied measurement. Pires et al. include
relative solvent accessibility and append pH and temperature when available. An absent measurement
is omitted, not represented by zero.

Source: D. E. V. Pires, D. B. Ascher and T. L. Blundell, “mCSM: predicting the effects of
mutations in proteins using graph-based signatures”, *Bioinformatics* 30 (2014), 335–342,
§§1.2, 2.1 and Algorithm 1, <https://doi.org/10.1093/bioinformatics/btt691> (PMC3904523).
-/

@[expose] public section

namespace Domains.Biology.Biophysics.CutoffScanningSignature

/-- For any type `A` and `a : A`, `singleClass a = ()`: every atom has the sole label of `Unit`. -/
def singleClass {A : Type*} (_ : A) : Unit := ()

/-- The scan alphabet with exactly two distinct elements, `polar` and `hydrophobic`. -/
inductive Polarity | polar | hydrophobic
  deriving DecidableEq

/-- The enumeration of `Polarity` is `{polar, hydrophobic}`. -/
instance : Fintype Polarity where
  elems := {.polar, .hydrophobic}
  complete x := by cases x <;> simp

/-- The pharmacophore alphabet consists of exactly eight classes: hydrophobic, positive, negative,
hydrogen acceptor, hydrogen donor, aromatic, sulphur, and neutral. -/
inductive Pharmacophore
  | hydrophobic | positive | negative | hydrogenAcceptor | hydrogenDonor | aromatic | sulphur
  | neutral
  deriving DecidableEq

/-- The enumeration of `Pharmacophore` contains its eight distinct class labels, each once. -/
instance : Fintype Pharmacophore where
  elems := {.hydrophobic, .positive, .negative, .hydrogenAcceptor, .hydrogenDonor, .aromatic,
    .sulphur, .neutral}
  complete x := by cases x <;> simp

/-- For finite atoms `A`, positions `pos : A → ℝ³`, a nonempty residue `R ⊆ A`, and `ρ : ℝ`,
return `{a ∈ A | dist (pos a) c ≤ ρ}`, where `c = (∑ b ∈ R, pos b) / |R|` is the equal-weight
centroid. The boundary is included, and a negative radius selects no atoms. -/
noncomputable def environment {A : Type*} [Fintype A] (pos : A → EuclideanSpace ℝ (Fin 3))
    (residue : {s : Finset A // s.Nonempty}) (ρ : ℝ) : Finset A :=
  Finset.univ.filter fun a ↦ dist (pos a) (residue.val.centroid ℝ pos) ≤ ρ

/-- For finite atoms `A`, `pos : A → ℝ³`, a nonempty residue `R`, any real `ρ`, and `a : A`,
`a ∈ environment pos R ρ ↔ dist (pos a) (R.centroid ℝ pos) ≤ ρ`, using the equal-weight centroid. -/
@[simp] theorem mem_environment {A : Type*} [Fintype A] (pos : A → EuclideanSpace ℝ (Fin 3))
    (residue : {s : Finset A // s.Nonempty}) (ρ : ℝ) (a : A) :
    a ∈ environment pos residue ρ ↔ dist (pos a) (residue.val.centroid ℝ pos) ≤ ρ := by
  simp [environment]

/-- For finite atoms `A`, `pos : A → ℝ³`, an affine isometry `f : ℝ³ → ℝ³`, a nonempty residue `R`,
and `ρ : ℝ`, `environment (f ∘ pos) R ρ = environment pos R ρ` as sets of atom identities. -/
theorem environment_affineIsometry {A : Type*} [Fintype A] (pos : A → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (residue : {s : Finset A // s.Nonempty}) (ρ : ℝ) :
    environment (f ∘ pos) residue ρ = environment pos residue ρ := by
  have hc : f (residue.val.centroid ℝ pos) = residue.val.centroid ℝ (f ∘ pos) :=
    residue.val.map_affineCombination pos _
      (residue.val.sum_centroidWeights_eq_one_of_nonempty ℝ residue.property) f.toAffineMap
  ext a
  simp only [mem_environment, ← hc, Function.comp_apply, f.isometry.dist_eq]

variable {A L X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- For any atom type `A`, positions `pos : A → X` in a pseudometric space and `δ : ℝ`, the
simple graph on `A` has an edge `x ~ y` exactly when `x ≠ y` and `dist (pos x) (pos y) ≤ δ`. -/
def contactGraph (pos : A → X) (δ : ℝ) : SimpleGraph A :=
  @MathlibExt.Topology.TDA.ripsGraph A (PseudoMetricSpace.induced pos inferInstance) δ

/-- For `pos : A → X` in a pseudometric space, `δ : ℝ`, and any atoms `x, y`,
`(contactGraph pos δ).Adj x y ↔ x ≠ y ∧ dist (pos x) (pos y) ≤ δ`. -/
@[simp] theorem contactGraph_adj (pos : A → X) (δ : ℝ) (x y : A) :
    (contactGraph pos δ).Adj x y ↔ x ≠ y ∧ dist (pos x) (pos y) ≤ δ := Iff.rfl

/-- For atoms with decidable equality, `pos : A → X` in a pseudometric space and `δ : ℝ`,
decide adjacency of `x, y` by deciding `x ≠ y ∧ dist (pos x) (pos y) ≤ δ`. -/
noncomputable instance (pos : A → X) (δ : ℝ) [DecidableEq A] :
    DecidableRel (contactGraph pos δ).Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧ dist (pos x) (pos y) ≤ δ))

/-- For `pos : A → X`, an isometry `f : X → Y` of pseudometric spaces, and `δ : ℝ`,
`contactGraph (f ∘ pos) δ = contactGraph pos δ` as graphs on the same type `A`. -/
theorem contactGraph_isometry (pos : A → X) {f : X → Y} (hf : Isometry f) (δ : ℝ) :
    contactGraph (f ∘ pos) δ = contactGraph pos δ := by
  ext x y
  simp [hf.dist_eq]

variable [Fintype A] [DecidableEq A] [DecidableEq L]

/-- Given finite atoms `A`, positions `pos : A → X` in a pseudometric space, labels `ℓ : A → L`,
`δ : ℝ`, and `p : Sym2 L`, count the unordered pairs `{x, y}` such that `x ≠ y`,
`dist (pos x) (pos y) ≤ δ`, and `{ℓ x, ℓ y} = p`. Each pair counts once, including when the two
labels coincide; equality on `A` and `L` is decidable. -/
noncomputable def classPairCount (pos : A → X) (label : A → L) (δ : ℝ) (p : Sym2 L) : ℕ :=
  ((contactGraph pos δ).edgeFinset.filter fun e ↦ e.map label = p).card

/-- For finite atoms `A`, positions in a pseudometric space, labels `ℓ : A → L` with decidable
equality on `A` and `L`, `δ : ℝ`, and `u, v : L`, the counts satisfy
`classPairCount pos ℓ δ s(u, v) = classPairCount pos ℓ δ s(v, u)`. -/
theorem classPairCount_swap (pos : A → X) (label : A → L) (δ : ℝ) (u v : L) :
    classPairCount pos label δ s(u, v) = classPairCount pos label δ s(v, u) :=
  congrArg (classPairCount pos label δ) Sym2.eq_swap

/-- For finite atoms `A`, positions `pos : A → X` in a pseudometric space, labels `ℓ : A → L`,
and `p : Sym2 L`, if `δ₁ ≤ δ₂` in `ℝ` then `classPairCount pos ℓ δ₁ p ≤ classPairCount pos ℓ δ₂ p`.
Equality on `A` and `L` is decidable. -/
theorem classPairCount_mono (pos : A → X) (label : A → L) (p : Sym2 L) :
    Monotone (fun δ ↦ classPairCount pos label δ p) := by
  intro δ₁ δ₂ h
  apply Finset.card_le_card <| Finset.filter_subset_filter _ <| SimpleGraph.edgeFinset_mono ?_
  exact fun _ _ hxy ↦ ⟨hxy.1, hxy.2.trans h⟩

/-- For finite atoms `A` and classes `L`, both with decidable equality, positions `pos : A → X`
in a pseudometric space, labels `ℓ : A → L`, and `δ : ℝ`,
`∑ p : Sym2 L, classPairCount pos ℓ δ p = |E(contactGraph pos δ)|`. The sum includes equal-label
bins; every unordered edge contributes exactly once. -/
theorem sum_classPairCount [Fintype L] (pos : A → X) (label : A → L) (δ : ℝ) :
    ∑ p : Sym2 L, classPairCount pos label δ p = (contactGraph pos δ).edgeFinset.card := by
  simpa [classPairCount] using Finset.sum_card_fiberwise_eq_card_filter
    (contactGraph pos δ).edgeFinset Finset.univ (Sym2.map label)

/-- For finite atoms `A`, positions `pos : A → X` in a pseudometric space, labels `ℓ : A → L`,
`δ : ℝ`, and `p : Sym2 L`, `classPairCount pos ℓ δ p ≤ #{{x, y} | x ≠ y, {ℓ x, ℓ y} = p}`.
The right side counts unordered pairs without a distance cutoff. Equality on `A, L` is decidable. -/
theorem classPairCount_le_saturated (pos : A → X) (label : A → L) (δ : ℝ) (p : Sym2 L) :
    classPairCount pos label δ p ≤
      ((⊤ : SimpleGraph A).edgeFinset.filter fun e ↦ e.map label = p).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (SimpleGraph.edgeFinset_mono le_top))

/-- For finite atoms `A`, positions `pos : A → X` in a pseudometric space, labels `ℓ : A → L`,
`δ : ℝ`, and `p : Sym2 L`, suppose `dist (pos x) (pos y) ≤ δ` whenever `x ≠ y`. Then
`classPairCount pos ℓ δ p = #{{x, y} | x ≠ y, {ℓ x, ℓ y} = p}`, counting unordered pairs.
Equality on `A` and `L` is decidable. -/
theorem classPairCount_eq_saturated (pos : A → X) (label : A → L) (δ : ℝ) (p : Sym2 L)
    (h : ∀ x y, x ≠ y → dist (pos x) (pos y) ≤ δ) :
    classPairCount pos label δ p =
      ((⊤ : SimpleGraph A).edgeFinset.filter fun e ↦ e.map label = p).card := by
  have hg : contactGraph pos δ = ⊤ := by
    ext x y
    exact ⟨And.left, fun hxy ↦ ⟨hxy, h x y hxy⟩⟩
  unfold classPairCount
  rw [SimpleGraph.edgeFinset_inj.mpr hg]

/-- For finite atoms `B`, positions `pos : B → ℝ³`, a nonempty residue `R`, any `ρ : ℝ`, and
labels `ℓ : B → L` with decidable equality on `B, L`, let `E = environment pos R ρ`. For each
`p : Sym2 L`, the count on `E` at cutoff `2ρ` equals the number of all unordered pairs `{x, y}`
in `E` with `x ≠ y` and `{ℓ x, ℓ y} = p`. -/
theorem environment_saturated {B : Type*} [Fintype B] [DecidableEq B]
    (pos : B → EuclideanSpace ℝ (Fin 3)) (residue : {s : Finset B // s.Nonempty}) (ρ : ℝ)
    (label : B → L) (p : Sym2 L) :
    let atoms := environment pos residue ρ
    classPairCount (fun a : atoms ↦ pos a) (fun a ↦ label a) (2 * ρ) p =
      ((⊤ : SimpleGraph atoms).edgeFinset.filter fun e ↦ e.map (fun a ↦ label a.val) = p).card := by
  dsimp only
  apply classPairCount_eq_saturated
  intro x y _
  rw [two_mul]
  exact (dist_triangle_right _ _ (residue.val.centroid ℝ pos)).trans
    (add_le_add ((mem_environment ..).mp x.property) ((mem_environment ..).mp y.property))

/-- For finite atoms `A`, positions `pos : A → X`, an isometry `f : X → Y` of pseudometric spaces,
labels `ℓ : A → L`, `δ : ℝ`, and `p : Sym2 L`, `classPairCount (f ∘ pos) ℓ δ p` equals
`classPairCount pos ℓ δ p`. Equality on `A` and `L` is decidable. -/
theorem classPairCount_isometry (pos : A → X) (label : A → L) {f : X → Y} (hf : Isometry f)
    (δ : ℝ) (p : Sym2 L) : classPairCount (f ∘ pos) label δ p = classPairCount pos label δ p := by
  unfold classPairCount
  rw [SimpleGraph.edgeFinset_inj.mpr (contactGraph_isometry pos hf δ)]

/-- For a finite set `atoms` of residue atoms, a labeling `label : B → P` with decidable
class equality, and `p : P`, the count is `#{a ∈ atoms | label a = p}`. Pires et al. count
all atoms of each residue; passing just its side chain restricts the same count. -/
def residueCounts {B P : Type*} [DecidableEq P] (atoms : Finset B) (label : B → P)
    (p : P) : ℕ := (atoms.filter fun a ↦ label a = p).card

/-- For any class type `P`, count functions `wt, mt : P → ℕ`, and `p : P`,
`pharmacophoreChange wt mt p = (mt p : ℤ) - (wt p : ℤ)`. A loss has negative sign. -/
def pharmacophoreChange {P : Type*} (wt mt : P → ℕ) (p : P) : ℤ := (mt p : ℤ) - wt p

/-- For `K : ℕ`, a grid consists of real `min > 0` and `step > 0`. Its `K` sampled cutoffs
are `min + k · step` for `0 ≤ k < K`; when `K = 0` there are no samples. -/
structure CutoffGrid (K : ℕ) where
  /-- The positive real offset `min` in `δₖ = min + k · step` (the first cutoff if `K > 0`). -/
  min : ℝ
  /-- The positive real increment `step` in `δₖ = min + k · step` for `k < K`. -/
  step : ℝ
  /-- The grid's offset satisfies `0 < min`, even for `K = 0`. -/
  min_pos : 0 < min
  /-- The grid's increment satisfies `0 < step`, even for `K ≤ 1`. -/
  step_pos : 0 < step

/-- For a grid with `K : ℕ` samples and real `min, step > 0`, the cutoff at `k : Fin K` is
`g.cutoff k = g.min + k · g.step`, indexing from zero. -/
def CutoffGrid.cutoff {K : ℕ} (g : CutoffGrid K) (k : Fin K) : ℝ := g.min + k.val * g.step

/-- For `n : ℕ` and a grid `g` of `n + 1` samples with real `min, step > 0`, the last sample is
`g.cutoff (Fin.last n) = g.min + n · g.step`. -/
@[simp] theorem CutoffGrid.cutoff_last {n : ℕ} (g : CutoffGrid (n + 1)) :
    g.cutoff (Fin.last n) = g.min + n * g.step := rfl

/-- For a grid `g` of `K : ℕ` samples with real `min, step > 0`, if `i < j` in `Fin K` then
`g.cutoff i < g.cutoff j`, since `min + i · step < min + j · step`. -/
theorem CutoffGrid.strictMono_cutoff {K : ℕ} (g : CutoffGrid K) : StrictMono g.cutoff := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) g.step_pos) _

/-- For `K : ℕ` and class types `L, P`, `SignatureIndex K L P = (Fin K × Sym2 L) ⊕ P`.
A left index is a sampled cutoff and an unordered scan-class pair (equal classes allowed);
a right index is a pharmacophore class for the mutant-minus-wild-type residue count. -/
abbrev SignatureIndex (K : ℕ) (L P : Type*) := (Fin K × Sym2 L) ⊕ P

/-- For finite atoms `A`, positions `pos : A → X` in a pseudometric space, scan labels `ℓ : A → L`
with decidable equality on `A, L`, and counts `wt, mt : P → ℕ`, form the integer vector whose
`(k, q)` entry is `classPairCount pos ℓ (min + k · step) q`, and whose `p : P` entry is
`(mt p : ℤ) - (wt p : ℤ)`. Here `k < K`, `q : Sym2 L`, and the grid has real `min, step > 0`. -/
noncomputable def signature {K : ℕ} {P : Type*} (g : CutoffGrid K) (pos : A → X) (label : A → L)
    (wt mt : P → ℕ) : SignatureIndex K L P → ℤ :=
  Sum.elim (fun kp ↦ (classPairCount pos label (g.cutoff kp.1) kp.2 : ℤ))
    (pharmacophoreChange wt mt)

/-- For `K : ℕ` and finite class types `L, P`, the number of structural coordinates is
`|SignatureIndex K L P| = K · (|L| · (|L| + 1) / 2) + |P|`: each cutoff has one bin per
unordered pair of scan classes, including equal pairs. -/
theorem card_signatureIndex (K : ℕ) (L P : Type*) [Fintype L] [Fintype P] :
    Fintype.card (SignatureIndex K L P) =
      K * (Fintype.card L * (Fintype.card L + 1) / 2) + Fintype.card P := by
  simp [SignatureIndex, Sym2.card, Nat.choose_two_right, Nat.mul_comm (Fintype.card L + 1)]

/-- For finite atoms `A`, positions `pos : A → X`, an isometry `f : X → Y` of pseudometric
spaces, scan labels `ℓ : A → L` with decidable equality on `A, L`, and counts `wt, mt : P → ℕ`,
`signature g (f ∘ pos) ℓ wt mt = signature g pos ℓ wt mt` for any positive uniform grid `g`. -/
theorem signature_isometry {K : ℕ} {P : Type*} (g : CutoffGrid K) (pos : A → X) (label : A → L)
    (wt mt : P → ℕ) {f : X → Y} (hf : Isometry f) :
    signature g (f ∘ pos) label wt mt = signature g pos label wt mt := by
  funext i
  cases i with
  | inl kp => exact congrArg Int.ofNat (classPairCount_isometry pos label hf _ _)
  | inr p => rfl

/-- For a finite wild-type atom type `A`, positions `pos : A → ℝ³`, a nonempty wild-type
residue `R`, and `ρ : ℝ`, put `E = {a | dist (pos a) (centroid R) ≤ ρ}` using the equal-weight
centroid. For a grid `δₖ = min + k · step` (`k < K`, `min, step > 0`) and labels in `L`, the
coordinate `(k, q)` counts unordered distinct pairs in `E` of label pair `q` at distance `≤ δₖ`.
The coordinate `p : P` is `residueCounts mutAtoms mutLabel p - residueCounts wtAtoms wtLabel p`
in `ℤ`, for finite mutant atoms and `wtAtoms ⊆ R`. Use both whole residues for the source's
counts, or supply their side chains for a restricted count. Equality on `A`, `L`, `P` is decidable;
no mutant positions are inputs. -/
noncomputable def siteSignature {K : ℕ} {B P : Type*} [DecidableEq P]
    (g : CutoffGrid K) (pos : A → EuclideanSpace ℝ (Fin 3))
    (residue : {s : Finset A // s.Nonempty}) (ρ : ℝ) (label : A → L)
    (wtAtoms : {s : Finset A // s ⊆ residue.val}) (mutAtoms : Finset B)
    (wtLabel : A → P) (mutLabel : B → P) : SignatureIndex K L P → ℤ :=
  signature g (fun a : environment pos residue ρ ↦ pos a) (fun a ↦ label a)
    (residueCounts wtAtoms.val wtLabel) (residueCounts mutAtoms mutLabel)

/-- For a finite atom type `A`, positions `pos : A → ℝ³`, a nonempty residue `R`, any radius
`ρ : ℝ` and affine isometry `f : ℝ³ → ℝ³`, the site signatures at `f ∘ pos` and `pos` are equal
as integer-valued functions. Both use the same positive uniform grid, labels, wild-type atoms
`wtAtoms ⊆ R`, finite mutant atoms and pharmacophore labels, with decidable equality on the
atoms `A` and class types `L` and `P`. The centroid is recomputed at the moved positions. -/
theorem siteSignature_affineIsometry {K : ℕ} {B P : Type*} [DecidableEq P]
    (g : CutoffGrid K) (pos : A → EuclideanSpace ℝ (Fin 3))
    (residue : {s : Finset A // s.Nonempty}) (ρ : ℝ) (label : A → L)
    (wtAtoms : {s : Finset A // s ⊆ residue.val}) (mutAtoms : Finset B)
    (wtLabel : A → P) (mutLabel : B → P)
    (f : EuclideanSpace ℝ (Fin 3) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    siteSignature g (f ∘ pos) residue ρ label wtAtoms mutAtoms wtLabel mutLabel =
      siteSignature g pos residue ρ label wtAtoms mutAtoms wtLabel mutLabel := by
  unfold siteSignature
  rw [environment_affineIsometry pos f residue ρ]
  exact signature_isometry g (fun a : environment pos residue ρ ↦ pos a) _ _ _ f.isometry

/-- The measurement index type has precisely three elements: `pH`, `temperature`, and
`relativeSolventAccessibility`. A finite subset indexes the measurements supplied for a residue. -/
inductive Measurement | pH | temperature | relativeSolventAccessibility
  deriving DecidableEq

/-- The enumeration of `Measurement` is `{pH, temperature, relativeSolventAccessibility}`. -/
instance : Fintype Measurement where
  elems := {.pH, .temperature, .relativeSolventAccessibility}
  complete x := by cases x <;> simp

/-- Given `v : I → ℤ`, a finite set `M` of measurement indices, and `value : M → ℝ`, return the
function on `I ⊕ M` with `inl i ↦ (v i : ℝ)` and `inr m ↦ value m`. Missing indices are omitted. -/
def appendMeasurements {I : Type*} (v : I → ℤ) (available : Finset Measurement)
    (value : available → ℝ) : I ⊕ ↥available → ℝ := Sum.elim (fun i ↦ (v i : ℝ)) value

/-- The full signature of a mutation. Let `pos : A → ℝ³` locate a finite set of wild-type atoms,
`R` be a nonempty wild-type residue, and `E` the atoms at distance `≤ ρ` from its equal-weight
centroid (`ρ : ℝ`). At `(k, q)`, for `k < K`, count the unordered pairs of distinct atoms in `E`
with label pair `q : Sym2 L` at distance `≤ min + k · step`, where `min, step > 0`. At `p : P`,
subtract the number of wild-type atoms labeled `p` from the number of mutant atoms labeled `p`.
These counts use the supplied `wtAtoms ⊆ R` and finite `mutAtoms` (the whole residues in the
source); equality on `A`, `L`, and `P` is decidable. On each `m ∈ available`, return `value m`.
All three blocks take values in `ℝ`; a missing measurement has no coordinate. -/
noncomputable def mutationSignature {K : ℕ} {B P : Type*} [DecidableEq P]
    (g : CutoffGrid K) (pos : A → EuclideanSpace ℝ (Fin 3))
    (residue : {s : Finset A // s.Nonempty}) (ρ : ℝ) (label : A → L)
    (wtAtoms : {s : Finset A // s ⊆ residue.val}) (mutAtoms : Finset B)
    (wtLabel : A → P) (mutLabel : B → P) (available : Finset Measurement)
    (value : available → ℝ) : SignatureIndex K L P ⊕ ↥available → ℝ :=
  appendMeasurements (siteSignature g pos residue ρ label wtAtoms mutAtoms wtLabel mutLabel)
    available value

/-- For a finite wild-type atom type `A`, positions `pos : A → ℝ³`, a nonempty wild-type residue
`R`, any `ρ : ℝ`, and an affine isometry `f : ℝ³ → ℝ³`, the full mutation signatures at `f ∘ pos`
and `pos` are equal on every coordinate. The positive uniform grid, scan labels, counted atoms
(`wtAtoms ⊆ R` and finite `mutAtoms`), pharmacophore labels, available measurements and their
real values are held fixed; equality on `A` and on both label types is decidable. -/
theorem mutationSignature_affineIsometry {K : ℕ} {B P : Type*} [DecidableEq P]
    (g : CutoffGrid K) (pos : A → EuclideanSpace ℝ (Fin 3))
    (residue : {s : Finset A // s.Nonempty}) (ρ : ℝ) (label : A → L)
    (wtAtoms : {s : Finset A // s ⊆ residue.val}) (mutAtoms : Finset B)
    (wtLabel : A → P) (mutLabel : B → P) (available : Finset Measurement)
    (value : available → ℝ) (f : EuclideanSpace ℝ (Fin 3) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    mutationSignature g (f ∘ pos) residue ρ label wtAtoms mutAtoms wtLabel mutLabel
        available value =
      mutationSignature g pos residue ρ label wtAtoms mutAtoms wtLabel mutLabel available value :=
  congrArg (fun v ↦ appendMeasurements v available value)
    (siteSignature_affineIsometry g pos residue ρ label wtAtoms mutAtoms wtLabel mutLabel f)

/-- For `K : ℕ`, finite class types `L, P`, and a finite set `M` of available measurements,
`|(Fin K × Sym2 L ⊕ P) ⊕ M| = K · (|L| · (|L| + 1) / 2) + |P| + |M|`. -/
theorem card_withMeasurements (K : ℕ) (L P : Type*) [Fintype L] [Fintype P]
    (available : Finset Measurement) :
    Fintype.card (SignatureIndex K L P ⊕ ↥available) =
      K * (Fintype.card L * (Fintype.card L + 1) / 2) + Fintype.card P + available.card := by
  rw [Fintype.card_sum, card_signatureIndex, Fintype.card_coe]

end Domains.Biology.Biophysics.CutoffScanningSignature
