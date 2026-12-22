/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: June Kim, Muse
-/

module

public import MathlibExt.Algebra.Homology.SpectralSequence.ConvergesTo

/-!
# Consequences of convergence: edge maps and degeneration

Given `conv : E.ConvergesTo C H` with the decreasing filtration
`Hⁿ = F⁰ ⊇ F¹ ⊇ … ⊇ F^{n+1} = 0` and `Gr^p ≅ E∞^{p,n-p}`:

* **Edge maps at `E∞`-level.** The top quotient gives an epimorphism
  `convEdgeProj : Hⁿ ↠ E∞^{0,n}`, and the bottom piece a monomorphism
  `convEdgeIncl : E∞^{n,0} ↪ Hⁿ`. The naive `E₂`-level maps in these
  directions do not exist in general (`E∞^{0,n} ⊆ E₂^{0,n}` is a subobject
  while `E₂^{n,0} ↠ E∞^{n,0}` is a quotient), but unconditionally:
  `E∞^{0,n} ↪ E₂^{0,n}` (`EinfToE2ZeroCol`, iterated kernels, since
  differentials into `(0, n)` vanish) and `E₂^{n,0} ↠ E∞^{n,0}`
  (`E2ToEinfZeroRow`, iterated cokernels, since differentials out of
  `(n, 0)` vanish). Hence `edgeProjToE2 : Hⁿ → E₂^{0,n}` and
  `rowEdgeFromE2 : E₂^{n,0} → Hⁿ` exist unconditionally.
* **Degeneration**: if the `E₂`-page is concentrated in a single row
  (`q = 0`) then `E₂^{n,0} ≅ E∞^{n,0}` (`degenRowE₂Einf`); dually for a single
  column (`degenColE₂Einf`). Combined with the edge maps these promote to
  `E₂`-level maps `E₂^{n,0} → Hⁿ` (row degeneration) and
  `Hⁿ → E₂^{0,n}` (column degeneration).
-/

@[expose] public section

namespace CategoryTheory

open Category Limits ZeroObject

variable (C : Type*) [Category C] [Abelian C]

namespace SpectralSequence

variable (E : E₂CohomologicalSpectralSequenceNat C)

/-- Propagation for row degeneration: if the `E₂`-page vanishes off row
`q = 0`, so does every later page. -/
theorem pageZeroRowOfE₂ZeroRow
    (hvan : ∀ p q : ℕ, q ≠ 0 → IsZero ((E.page 2 (by omega)).X (p, q)))
    (k p q : ℕ) (hq : q ≠ 0) :
    IsZero ((E.page (((2 + k : ℕ)) : ℤ) (by omega)).X (p, q)) := by
  induction k with
  | zero => exact hvan p q hq
  | succ k ih =>
    have hHom : IsZero
        (((E.page (((2 + k : ℕ)) : ℤ) (by omega)).homology (p, q))) := by
      apply ShortComplex.isZero_homology_of_isZero_X₂
      exact ih
    exact hHom.of_iso
      (E.iso (((2 + k : ℕ)) : ℤ) (((2 + (k + 1) : ℕ)) : ℤ) (p, q) rfl
        (by omega)).symm

/-- Differentials into `(n, 0)` vanish on every page `R ≥ 2` under row
degeneration: a putative source sits off row `0`, hence is zero. -/
theorem degenRowHin
    (hvan : ∀ p q : ℕ, q ≠ 0 → IsZero ((E.page 2 (by omega)).X (p, q)))
    (n k : ℕ) (pq' : ℕ × ℕ) :
    (E.page (((2 + k : ℕ)) : ℤ) (by omega)).d pq' (n, 0) = 0 := by
  obtain ⟨p', q'⟩ := pq'
  by_cases h : (ComplexShape.spectralSequenceNat
      ((((2 + k : ℕ)) : ℤ), 1 - (((2 + k : ℕ)) : ℤ))).Rel (p', q') (n, 0)
  · rw [ComplexShape.spectralSequenceNat_rel_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hq' : q' ≠ 0 := by
      intro h0
      subst h0
      omega
    have hZ := pageZeroRowOfE₂ZeroRow C E hvan k p' q' hq'
    exact hZ.eq_of_src _ _
  · exact (E.page _ _).shape _ _ h

/-- Row-degeneration chain: `E₂^{n,0} ≅ E_{2+k}^{n,0}`. -/
noncomputable def degenRowChain
    (hvan : ∀ p q : ℕ, q ≠ 0 → IsZero ((E.page 2 (by omega)).X (p, q)))
    (n k : ℕ) :
    (E.page 2 (by omega)).X (n, 0) ≅
      (E.page (((2 + k : ℕ)) : ℤ) (by omega)).X (n, 0) := by
  induction k with
  | zero => exact Iso.refl _
  | succ k ih =>
    exact ih.trans (E.pageXIsoSuccOfVanishing C (((2 + k : ℕ)) : ℤ) (by omega)
      n 0 (degenRowHin C E hvan n k)
      (fun pq' => E.d_out_eq_zero_of_lt C (((2 + k : ℕ)) : ℤ) (by omega)
        n 0 (by omega) pq'))

/-- Row degeneration at `E∞`-level: `E₂^{n,0} ≅ E∞^{n,0}`. -/
noncomputable def degenRowE₂Einf
    (hvan : ∀ p q : ℕ, q ≠ 0 → IsZero ((E.page 2 (by omega)).X (p, q)))
    (n : ℕ) :
    (E.page 2 (by omega)).X (n, 0) ≅ E.Einf C n 0 :=
  (degenRowChain C E hvan n n).trans
    (E.EinfIsoLater C n 0 _ (by exact_mod_cast (by omega : n + 0 + 2 ≤ 2 + n))).symm

/-- Propagation for column degeneration. -/
theorem pageZeroColOfE₂ZeroCol
    (hcol : ∀ p q : ℕ, p ≠ 0 → IsZero ((E.page 2 (by omega)).X (p, q)))
    (k p q : ℕ) (hp : p ≠ 0) :
    IsZero ((E.page (((2 + k : ℕ)) : ℤ) (by omega)).X (p, q)) := by
  induction k with
  | zero => exact hcol p q hp
  | succ k ih =>
    have hHom : IsZero
        (((E.page (((2 + k : ℕ)) : ℤ) (by omega)).homology (p, q))) := by
      apply ShortComplex.isZero_homology_of_isZero_X₂
      exact ih
    exact hHom.of_iso
      (E.iso (((2 + k : ℕ)) : ℤ) (((2 + (k + 1) : ℕ)) : ℤ) (p, q) rfl
        (by omega)).symm

/-- Differentials out of `(0, n)` vanish on every page `R ≥ 2` under column
degeneration: a putative target sits off column `0`, hence is zero. -/
theorem degenColHout
    (hcol : ∀ p q : ℕ, p ≠ 0 → IsZero ((E.page 2 (by omega)).X (p, q)))
    (n k : ℕ) (pq' : ℕ × ℕ) :
    (E.page (((2 + k : ℕ)) : ℤ) (by omega)).d (0, n) pq' = 0 := by
  obtain ⟨p', q'⟩ := pq'
  by_cases h : (ComplexShape.spectralSequenceNat
      ((((2 + k : ℕ)) : ℤ), 1 - (((2 + k : ℕ)) : ℤ))).Rel (0, n) (p', q')
  · rw [ComplexShape.spectralSequenceNat_rel_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hp' : p' ≠ 0 := by
      intro h0
      subst h0
      simp only [Nat.cast_zero, zero_add] at h1
      have hR : (2 : ℤ) ≤ (((2 + k : ℕ)) : ℤ) := by omega
      omega
    have hZ := pageZeroColOfE₂ZeroCol C E hcol k p' q' hp'
    exact hZ.eq_of_tgt _ _
  · exact (E.page _ _).shape _ _ h

/-- Column-degeneration chain: `E₂^{0,n} ≅ E_{2+k}^{0,n}`. -/
noncomputable def degenColChain
    (hcol : ∀ p q : ℕ, p ≠ 0 → IsZero ((E.page 2 (by omega)).X (p, q)))
    (n k : ℕ) :
    (E.page 2 (by omega)).X (0, n) ≅
      (E.page (((2 + k : ℕ)) : ℤ) (by omega)).X (0, n) := by
  induction k with
  | zero => exact Iso.refl _
  | succ k ih =>
    exact ih.trans (E.pageXIsoSuccOfVanishing C (((2 + k : ℕ)) : ℤ) (by omega)
      0 n (fun pq' => E.d_in_eq_zero_of_lt C (((2 + k : ℕ)) : ℤ) (by omega)
        0 n (by omega) pq') (degenColHout C E hcol n k))

/-- Column degeneration at `E∞`-level: `E₂^{0,n} ≅ E∞^{0,n}`. -/
noncomputable def degenColE₂Einf
    (hcol : ∀ p q : ℕ, p ≠ 0 → IsZero ((E.page 2 (by omega)).X (p, q)))
    (n : ℕ) :
    (E.page 2 (by omega)).X (0, n) ≅ E.Einf C 0 n :=
  (degenColChain C E hcol n n).trans
    (E.EinfIsoLater C 0 n _ (by exact_mod_cast (by omega : 0 + n + 2 ≤ 2 + n))).symm

/-! ## Unconditional `E∞ ↔ E₂` maps on the border columns/rows -/

/-- Differentials into `(0, n)` vanish on every page `r ≥ 2` (sources would
have negative first coordinate). -/
theorem pageDInZeroCol (r : ℤ) (hr : 2 ≤ r) (n : ℕ) (pq' : ℕ × ℕ) :
    (E.page r hr).d pq' (0, n) = 0 :=
  E.d_in_eq_zero_of_lt C r hr 0 n (by omega) pq'

/-- One-step monomorphism `E_{r+1}^{0,n} ↪ E_r^{0,n}`: differentials into
`(0, n)` vanish, so the next page object is the kernel of the outgoing
differential. -/
noncomputable def pageXMonoStepZeroCol (r : ℤ) (hr : 2 ≤ r) (n : ℕ) :
    (E.page (r + 1) (by lia)).X (0, n) ⟶ (E.page r hr).X (0, n) := by
  have hf : ((E.page r hr).sc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (0, n))
      (0, n)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (0, n))).f
      = 0 :=
    E.pageDInZeroCol C r hr n _
  haveI := ShortComplex.HasHomology.mk'
    (ShortComplex.HomologyData.ofHasKernel ((E.page r hr).sc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (0, n))
      (0, n)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (0, n))) hf)
  exact (E.iso r (r + 1) (0, n) rfl hr).symm.hom ≫
    ((E.page r hr).homologyIsoSc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (0, n))
      (0, n)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (0, n))
      rfl rfl).hom ≫
    ((ShortComplex.HomologyData.ofHasKernel ((E.page r hr).sc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (0, n))
      (0, n)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (0, n)))
      hf).left.homologyIso).hom ≫
    kernel.ι (((E.page r hr).sc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (0, n))
      (0, n)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (0, n))).g)

/-- The one-step map is a monomorphism. -/
theorem pageXMonoStepZeroCol_mono (r : ℤ) (hr : 2 ≤ r) (n : ℕ) :
    Mono (E.pageXMonoStepZeroCol C r hr n) := by
  have h1 : Mono ((E.iso r (r + 1) (0, n) rfl hr).symm.hom) := inferInstance
  have h2 : Mono (((E.page r hr).homologyIsoSc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (0, n))
      (0, n)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (0, n))
      rfl rfl).hom) := inferInstance
  have h3 : Mono (((ShortComplex.HomologyData.ofHasKernel ((E.page r hr).sc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (0, n))
      (0, n)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (0, n)))
      (E.pageDInZeroCol C r hr n _)).left.homologyIso).hom) := inferInstance
  have h4 : Mono (kernel.ι (((E.page r hr).sc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (0, n))
      (0, n)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (0, n))).g)) :=
    inferInstance
  unfold pageXMonoStepZeroCol
  exact mono_comp' h1 (mono_comp' h2 (mono_comp' h3 h4))

/-- Iterated monomorphism `E_{2+k}^{0,n} ↪ E₂^{0,n}`. -/
noncomputable def einfToE2ChainZeroCol (n : ℕ) : (k : ℕ) →
    (E.page (((2 + k : ℕ)) : ℤ) (by omega)).X (0, n) ⟶
      (E.page 2 (by omega)).X (0, n)
  | 0 => 𝟙 _
  | k + 1 => E.pageXMonoStepZeroCol C (((2 + k : ℕ)) : ℤ) (by omega) n ≫
      einfToE2ChainZeroCol n k

/-- The iterated map is a monomorphism. -/
theorem einfToE2ChainZeroCol_mono (n k : ℕ) :
    Mono (E.einfToE2ChainZeroCol C n k) := by
  induction k with
  | zero =>
    simp only [einfToE2ChainZeroCol]
    infer_instance
  | succ k ih =>
    have h1 := E.pageXMonoStepZeroCol_mono C (((2 + k : ℕ)) : ℤ) (by omega) n
    simp only [einfToE2ChainZeroCol]
    exact mono_comp' h1 ih

/-- Unconditional monomorphism `E∞^{0,n} ↪ E₂^{0,n}`. -/
noncomputable def EinfToE2ZeroCol (n : ℕ) :
    E.Einf C 0 n ⟶ (E.page 2 (by omega)).X (0, n) :=
  (E.EinfIsoLater C 0 n _ (by exact_mod_cast (by omega : 0 + n + 2 ≤ 2 + n))).hom ≫
    E.einfToE2ChainZeroCol C n n

/-- The `E∞ → E₂` map on the left column is a monomorphism. -/
theorem EinfToE2ZeroCol_mono (n : ℕ) : Mono (E.EinfToE2ZeroCol C n) := by
  have h := E.einfToE2ChainZeroCol_mono C n n
  unfold EinfToE2ZeroCol
  exact mono_comp' (inferInstanceAs (Mono _)) h

/-- Differentials out of `(n, 0)` vanish on every page `r ≥ 2` (targets would
have negative second coordinate). -/
theorem pageDOutZeroRow (r : ℤ) (hr : 2 ≤ r) (n : ℕ) (pq' : ℕ × ℕ) :
    (E.page r hr).d (n, 0) pq' = 0 :=
  E.d_out_eq_zero_of_lt C r hr n 0 (by omega) pq'

/-- One-step epimorphism `E_r^{n,0} ↠ E_{r+1}^{n,0}`: differentials out of
`(n, 0)` vanish, so the next page object is the cokernel of the incoming
differential. -/
noncomputable def pageXEpiStepZeroRow (r : ℤ) (hr : 2 ≤ r) (n : ℕ) :
    (E.page r hr).X (n, 0) ⟶ (E.page (r + 1) (by lia)).X (n, 0) := by
  have hg : ((E.page r hr).sc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (n, 0))
      (n, 0)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (n, 0))).g
      = 0 :=
    E.pageDOutZeroRow C r hr n _
  haveI := ShortComplex.HasHomology.mk'
    (ShortComplex.HomologyData.ofHasCokernel ((E.page r hr).sc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (n, 0))
      (n, 0)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (n, 0))) hg)
  exact cokernel.π (((E.page r hr).sc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (n, 0))
      (n, 0)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (n, 0))).f) ≫
    ((ShortComplex.HomologyData.ofHasCokernel ((E.page r hr).sc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (n, 0))
      (n, 0)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (n, 0)))
      hg).left.homologyIso).inv ≫
    ((E.page r hr).homologyIsoSc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (n, 0))
      (n, 0)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (n, 0))
      rfl rfl).inv ≫
    (E.iso r (r + 1) (n, 0) rfl hr).hom

/-- The one-step map is an epimorphism. -/
theorem pageXEpiStepZeroRow_epi (r : ℤ) (hr : 2 ≤ r) (n : ℕ) :
    Epi (E.pageXEpiStepZeroRow C r hr n) := by
  have h1 : Epi (cokernel.π (((E.page r hr).sc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (n, 0))
      (n, 0)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (n, 0))).f)) :=
    inferInstance
  have h2 : Epi (((ShortComplex.HomologyData.ofHasCokernel ((E.page r hr).sc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (n, 0))
      (n, 0)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (n, 0)))
      (E.pageDOutZeroRow C r hr n _)).left.homologyIso).inv) := inferInstance
  have h3 : Epi (((E.page r hr).homologyIsoSc'
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (n, 0))
      (n, 0)
      ((ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ)).next (n, 0))
      rfl rfl).inv) := inferInstance
  have h4 : Epi ((E.iso r (r + 1) (n, 0) rfl hr).hom) := inferInstance
  unfold pageXEpiStepZeroRow
  exact epi_comp' h1 (epi_comp' h2 (epi_comp' h3 h4))

/-- Iterated epimorphism `E₂^{n,0} ↠ E_{2+k}^{n,0}`. -/
noncomputable def e2ToEinfChainZeroRow (n : ℕ) : (k : ℕ) →
    (E.page 2 (by omega)).X (n, 0) ⟶
      (E.page (((2 + k : ℕ)) : ℤ) (by omega)).X (n, 0)
  | 0 => 𝟙 _
  | k + 1 => e2ToEinfChainZeroRow n k ≫
      E.pageXEpiStepZeroRow C (((2 + k : ℕ)) : ℤ) (by omega) n

/-- The iterated map is an epimorphism. -/
theorem e2ToEinfChainZeroRow_epi (n k : ℕ) :
    Epi (E.e2ToEinfChainZeroRow C n k) := by
  induction k with
  | zero =>
    simp only [e2ToEinfChainZeroRow]
    infer_instance
  | succ k ih =>
    have h2 := E.pageXEpiStepZeroRow_epi C (((2 + k : ℕ)) : ℤ) (by omega) n
    simp only [e2ToEinfChainZeroRow]
    exact epi_comp' ih h2

variable (H : ℕ → C) (conv : E.ConvergesTo C H)

/-- Unconditional epimorphism `E₂^{n,0} ↠ E∞^{n,0}`. -/
noncomputable def E2ToEinfZeroRow (n : ℕ) :
    (E.page 2 (by omega)).X (n, 0) ⟶ E.Einf C n 0 :=
  E.e2ToEinfChainZeroRow C n n ≫
    (E.EinfIsoLater C n 0 _ (by exact_mod_cast (by omega : n + 0 + 2 ≤ 2 + n))).inv

/-- The `E₂ → E∞` map on the bottom row is an epimorphism. -/
theorem E2ToEinfZeroRow_epi (n : ℕ) : Epi (E.E2ToEinfZeroRow C n) := by
  have h := E.e2ToEinfChainZeroRow_epi C n n
  unfold E2ToEinfZeroRow
  exact epi_comp' h (inferInstanceAs (Epi _))

namespace ConvergesTo

/-- The bottom filtration step identifies with the abutment object. -/
noncomputable def filBotIso (n : ℕ) : (((conv.fil n).fil 0) : C) ≅ H n := by
  have htop : (conv.fil n).fil 0 = ⊤ := (conv.fil n).top
  rw [htop]
  exact asIso ((⊤ : Subobject (H n)).arrow)

/-- Edge projection: `Hⁿ ↠ E∞^{0,n}`, through the top graded quotient. -/
noncomputable def convEdgeProj (n : ℕ) : H n ⟶ E.Einf C 0 n :=
  (conv.filBotIso C E H n).symm.hom ≫
    cokernel.π (Subobject.ofLE ((conv.fil n).fil 1) ((conv.fil n).fil 0)
      (((conv.fil n).anti) (Nat.zero_le 1))) ≫
    (conv.gradedIso n 0 (Nat.zero_le n)).hom ≫
    (eqToIso (by rw [Nat.sub_zero])).hom

/-- The edge projection is an epimorphism. -/
theorem convEdgeProj_epi (n : ℕ) : Epi (conv.convEdgeProj C E H n) := by
  have h1 : Epi ((conv.filBotIso C E H n).symm.hom) := inferInstance
  have h2 : Epi (cokernel.π (Subobject.ofLE ((conv.fil n).fil 1)
    ((conv.fil n).fil 0) (((conv.fil n).anti) (Nat.zero_le 1)))) :=
    inferInstance
  have h3 : Epi ((conv.gradedIso n 0 (Nat.zero_le n)).hom) := inferInstance
  have h4 : Epi ((eqToIso (show E.Einf C 0 (n - 0) = E.Einf C 0 n from
    by rw [Nat.sub_zero])).hom) := inferInstance
  unfold convEdgeProj
  exact epi_comp' h1 (epi_comp' h2 (epi_comp' h3 h4))

/-- The last graded piece identifies with the top filtration step. -/
noncomputable def gradedLastIsoFilTop (n : ℕ) :
    (conv.fil n).graded C n ≅ (((conv.fil n).fil n : C)) := by
  have hZ : IsZero ((((conv.fil n).fil (n + 1)) : C)) := by
    rw [(conv.fil n).bot]
    exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
  have hmap : Subobject.ofLE ((conv.fil n).fil (n + 1)) ((conv.fil n).fil n)
      (((conv.fil n).anti) (Nat.le_succ n)) = 0 :=
    hZ.eq_of_src _ _
  unfold AbutmentFiltration.graded
  simp only [hmap]
  exact cokernelZeroIsoTarget

/-- Edge inclusion: `E∞^{n,0} ↪ Hⁿ` through the top filtration step. -/
noncomputable def convEdgeIncl (n : ℕ) : E.Einf C n 0 ⟶ H n :=
  (eqToIso (show E.Einf C n 0 = E.Einf C n (n - n) from
    by rw [Nat.sub_self])).hom ≫
    (conv.gradedIso n n le_rfl).inv ≫
    (conv.gradedLastIsoFilTop C E H n).hom ≫ ((conv.fil n).fil n).arrow

/-- The edge inclusion is a monomorphism. -/
theorem convEdgeIncl_mono (n : ℕ) : Mono (conv.convEdgeIncl C E H n) := by
  unfold convEdgeIncl
  infer_instance

/-- The `E₂`-level edge map out of the abutment: `Hⁿ → E₂^{0,n}`,
through `E∞^{0,n}`. -/
noncomputable def edgeProjToE2 (n : ℕ) :
    H n ⟶ (E.page 2 (by omega)).X (0, n) :=
  conv.convEdgeProj C E H n ≫ E.EinfToE2ZeroCol C n

/-- The `E₂`-level edge map into the abutment: `E₂^{n,0} → Hⁿ`,
through `E∞^{n,0}`. -/
noncomputable def rowEdgeFromE2 (n : ℕ) :
    (E.page 2 (by omega)).X (n, 0) ⟶ H n :=
  E.E2ToEinfZeroRow C n ≫ conv.convEdgeIncl C E H n

/-- Under column degeneration, the edge map promotes to an isomorphism
post-composed arrow `Hⁿ → E₂^{0,n}` via `E₂ ≅ E∞`. -/
noncomputable def degenColEdgeMap
    (hcol : ∀ p q : ℕ, p ≠ 0 → IsZero ((E.page 2 (by omega)).X (p, q)))
    (n : ℕ) :
    H n ⟶ (E.page 2 (by omega)).X (0, n) :=
  conv.convEdgeProj C E H n ≫ (degenColE₂Einf C E hcol n).inv

/-- Under row degeneration, the edge map promotes to `E₂^{n,0} → Hⁿ`
via `E₂ ≅ E∞`. -/
noncomputable def degenRowEdgeMap
    (hvan : ∀ p q : ℕ, q ≠ 0 → IsZero ((E.page 2 (by omega)).X (p, q)))
    (n : ℕ) :
    (E.page 2 (by omega)).X (n, 0) ⟶ H n :=
  (degenRowE₂Einf C E hvan n).hom ≫ conv.convEdgeIncl C E H n

end ConvergesTo

end SpectralSequence

end CategoryTheory
