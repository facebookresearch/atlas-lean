/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Evaluation
public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Value

/-!
# Transcendence from a finite system of power series

The rational rows give two realizations of the same linear form, one formal and one at the
points of the orbit. A hypothetical algebraic irrational value puts all auxiliary coefficients
in one number field. Its degree determines the order of vanishing to impose.
-/

open Filter Submodule Module
open scoped RatFunc Polynomial PowerSeries LaurentSeries Topology

namespace AutomaticDecimalTranscendence

variable {σ K : Type} [Fintype σ] [Field K] [CharZero K] [Algebra K ℝ]

private theorem injective_fst (K : Type) [Field K] [Algebra K ℝ] (z : ℕ → ℝ) :
    Function.Injective (fun x : seriesPairs K z => x.val.1) := by
  intro a b h
  change a.val.1 = b.val.1 at h
  apply Subtype.ext
  refine Prod.ext h ?_
  funext n
  have ha := (mem_seriesPairs.mp a.property).2 n
  rw [h] at ha
  exact ha.unique ((mem_seriesPairs.mp b.property).2 n)

private theorem lift_mem (z : ℕ → ℚ) (F : ℚ⟦X⟧) (g : ℕ → ℝ)
    (h : Summable (terms F (1 / 2))) (hg : ∀ n, HasSum (terms F (z n)) (g n)) :
    (PowerSeries.map (algebraMap ℚ K) F, g) ∈ seriesPairs K (fun n => (z n : ℝ)) := by
  have he (x : ℝ) : terms (PowerSeries.map (algebraMap ℚ K) F) x = terms F x := by
    funext n
    rw [terms, terms, PowerSeries.coeff_map, ← RingHom.comp_apply,
      RingHom.ext_rat ((algebraMap K ℝ).comp (algebraMap ℚ K)) (algebraMap ℚ ℝ)]
  apply mem_seriesPairs.mpr
  simp only [he]
  exact ⟨h, hg⟩

private theorem irrational_germ (α : ℝ) (hn : ∀ q : ℚ, α ≠ q) :
    seq (fun _ => α) ∉ Set.range (mapSeq (algebraMap ℚ ℝ)) := by
  rintro ⟨x, hx⟩
  induction x using Germ.inductionOn with
  | _ f =>
    change mapSeq (algebraMap ℚ ℝ) (seq f) = _ at hx
    rw [mapSeq_seq] at hx
    obtain ⟨n, h⟩ := (Germ.coe_eq.mp hx).exists
    exact hn (f n) h.symm

omit [Algebra K ℝ] in
private theorem polynomial_maps {R : Type} [CommRing R] [Algebra ℚ R]
    (P : R →+* K⟦X⟧) (V : R →+* SeqGerm ℝ) (z : ℕ → ℚ) (x : R)
    (hx : P x = PowerSeries.X) (hv : V x = seq (fun n => (z n : ℝ))) :
    ∃ Z : ℚ[X] →+* R, (∀ p : ℚ[X], (P (Z p) : K⸨X⸩) =
        liftSeries (algebraMap ℚ K) (algebraMap ℚ⟮X⟯ ℚ⸨X⸩ (p : ℚ⟮X⟯))) ∧
      ∀ p : ℚ[X], V (Z p) = mapSeq (algebraMap ℚ ℝ) (seq fun n => p.eval (z n)) := by
  let Z := Polynomial.eval₂RingHom (algebraMap ℚ R) x
  have hX : Z Polynomial.X = x := Polynomial.eval₂_X _ _
  refine ⟨Z, ?_, ?_⟩
  · let e := liftSeries (algebraMap ℚ K)
    have he : ((HahnSeries.ofPowerSeries ℤ K).comp P).comp Z =
        e.comp (algebraMap ℚ[X] ℚ⸨X⸩) := by
      apply Polynomial.ringHom_ext' (RingHom.ext_rat _ _)
      rw [RingHom.comp_apply, hX, RingHom.comp_apply, hx, RingHom.comp_apply,
        Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X, liftSeries_coe,
        PowerSeries.map_X]
    intro p
    rw [← RatFunc.coe_coe, ← Polynomial.algebraMap_hahnSeries_apply]
    exact DFunLike.congr_fun he p
  · let E := RingHom.pi (fun n => Polynomial.evalRingHom (z n))
    have he : V.comp Z = (mapSeq (algebraMap ℚ ℝ)).comp (seq.comp E) := by
      apply Polynomial.ringHom_ext' (RingHom.ext_rat _ _)
      have h : E Polynomial.X = z := funext fun _ => Polynomial.eval_X
      rw [RingHom.comp_apply, hX, hv, RingHom.comp_apply, RingHom.comp_apply, h, mapSeq_seq]
      rfl
    exact fun p => DFunLike.congr_fun he p

omit [CharZero K] in
private theorem paired_values {ι : Type} [Fintype ι] {H : ℕ} (z : ℕ → ℚ)
    (Y : σ → ℕ → ℚ) (u : ι → σ → ℕ) (b : ι → Fin H → K) (w : ι → ℕ → ℝ)
    (he : ∑ i, mapSeq (algebraMap ℚ ℝ) (∏ s, seq (Y s) ^ u i s) * seq (w i) =
      ∑ i, mapSeq (algebraMap ℚ ℝ) (∏ s, seq (Y s) ^ u i s) *
        ∑ r, seq (fun _ => algebraMap K ℝ (b i r)) * seq (fun n => (z n : ℝ)) ^ r.val) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∑ i, ((∏ s, Y s n ^ u i s : ℚ) : ℝ) * w i n =
      ∑ i, ((∏ s, Y s n ^ u i s : ℚ) : ℝ) *
        ∑ r, algebraMap K ℝ (b i r) * (z n : ℝ) ^ r.val := by
  have hy (i : ι) : mapSeq (algebraMap ℚ ℝ) (∏ s, seq (Y s) ^ u i s) =
      seq (fun n => ((∏ s, Y s n ^ u i s : ℚ) : ℝ)) := by
    simp_rw [← map_pow, ← map_prod, mapSeq_seq]
    apply congrArg seq
    funext n
    change algebraMap ℚ ℝ (Pi.evalRingHom (fun _ : ℕ => ℚ) n (∏ s, Y s ^ u i s)) = _
    rw [map_prod (Pi.evalRingHom _ n)]
    simp_rw [map_pow (Pi.evalRingHom _ n)]
    rfl
  simp_rw [hy, ← map_pow, ← map_mul, ← map_sum, ← map_mul, ← map_sum] at he
  filter_upwards [Germ.coe_eq.mp he] with n hn
  simpa only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply] using hn

set_option maxHeartbeats 800000 in
-- Comparing both realizations of the series algebra requires unfolding the scalar towers.
private theorem no_algebraic_value [FiniteDimensional ℚ K]
    (p : ℕ) [NeZero p] (hp : 1 < p) (F : σ → ℚ⟦X⟧)
    (hF : ∀ i, (F i : ℚ⸨X⸩) ∈ span ℚ⟮X⟯ (Set.range fun j => LaurentSeries.expand ℚ p (F j)))
    (o : σ) (ho : F o = 1) (hs : ∀ i, Summable (terms (F i) (1 / 2)))
    (z : ℕ → ℚ) (hinj : Function.Injective z) (hz : ∀ n, 0 < (z n : ℝ) ∧ (z n : ℝ) ≤ 1 / 2)
    (ht : Tendsto (fun n => (z n : ℝ)) atTop (𝓝 0))
    (Y : σ → ℕ → ℚ) (hy : ∀ s n, |(Y s n : ℝ)| ≤ 2)
    (D : ℕ → ℕ) (hd : ∀ n, (D n : ℚ) * z n = 1)
    (hi : ∀ s n, IsIntegral ℤ ((D n : ℚ) * Y s n))
    (g : σ → ℕ → ℝ) (hg : ∀ i n, HasSum (terms (F i) (z n)) (g i n))
    (α : K) (ha : ∀ n, ∑ i, (Y i n : ℝ) * g i n = algebraMap K ℝ α)
    (hn : ∀ q : ℚ, algebraMap K ℝ α ≠ q) : False := by
  obtain ⟨j, hj⟩ := exists_substitution z hinj
  let _ := j.toAlgebra
  let R := seriesPairs K (fun n => (z n : ℝ))
  let P := (AlgHom.fst K K⟦X⟧ (ℕ → ℝ)).comp R.val
  let V := seq.comp ((AlgHom.snd K K⟦X⟧ (ℕ → ℝ)).comp R.val).toRingHom
  let e := liftSeries (algebraMap ℚ K)
  let q := mapSeq (algebraMap ℚ ℝ)
  let x : R := ⟨_, indeterminate_mem K (fun n => (z n : ℝ))⟩
  obtain ⟨Z, hP, hV⟩ := polynomial_maps P.toRingHom V z x rfl rfl
  let f (i : σ) : R := ⟨_, lift_mem z (F i) (g i) (hs i) (hg i)⟩
  let a := algebraMap K R α
  have hα : IsIntegral ℚ (P a : K⸨X⸩) := by
    let φ := ((HahnSeries.ofPowerSeries ℤ K).comp P.toRingHom).comp (algebraMap K R)
    exact (IsIntegral.of_finite ℚ α).map_of_comp_eq (RingHom.id ℚ) φ (RingHom.ext_rat _ _)
  have hY : ∑ i, q (seq (Y i)) * V (f i) = V a := by
    change ∑ i, mapSeq (algebraMap ℚ ℝ) (seq (Y i)) * seq (g i) =
      seq (fun _ => algebraMap K ℝ α)
    simp_rw [mapSeq_seq, ← map_mul, ← map_sum]
    apply congrArg seq
    funext n
    rw [Finset.sum_apply]
    exact ha n
  have hZ (p : ℚ[X]) : V (Z p) = q (algebraMap ℚ⟮X⟯ (SeqGerm ℚ) (p : ℚ⟮X⟯)) :=
    (hV p).trans (congrArg q (hj p).symm)
  have hf (i : σ) : (P (f i) : K⸨X⸩) = e (F i) :=
    (liftSeries_coe (algebraMap ℚ K) (F i)).symm
  obtain ⟨d, H, B, b, hb, w, hw, he⟩ := short_vector P (injective_fst K _) V q e Z hP hZ
    p hp F hF o ho f hf a hα (fun s => seq (Y s)) hY (irrational_germ _ hn) (finrank ℚ K) x
  apply hb
  exact vanishing_specialization j.toAlgebra z hz ht hj Y hy D hd hi B b w hw
    (paired_values z Y B.exp b (fun i => (w i).val.2) he)

/-- Let `p > 1` and let a finite family `F` of series in `ℚ[[X]]` summable at `1/2` contain `1`
and lie in the `ℚ(X)`-span of its substitutions `X ↦ X^p`. Suppose pairwise distinct rational
points in `(0, 1/2]` tend to zero and have natural reciprocals `D n`. At each point,
pair the convergent series values with a rational row bounded in absolute value by two whose
denominators divide `D n`. If all pairings give the same irrational real `α`, then `α` is
transcendental over `ℚ`. -/
public theorem transcendental_of_rows (p : ℕ) [NeZero p] (hp : 1 < p) (F : σ → ℚ⟦X⟧)
    (hF : ∀ i, (F i : ℚ⸨X⸩) ∈ span ℚ⟮X⟯ (Set.range fun j => LaurentSeries.expand ℚ p (F j)))
    (o : σ) (ho : F o = 1) (hs : ∀ i, Summable (terms (F i) (1 / 2)))
    (z : ℕ → ℚ) (hinj : Function.Injective z) (hz : ∀ n, 0 < (z n : ℝ) ∧ (z n : ℝ) ≤ 1 / 2)
    (ht : Tendsto (fun n => (z n : ℝ)) atTop (𝓝 0))
    (Y : σ → ℕ → ℚ) (hy : ∀ s n, |(Y s n : ℝ)| ≤ 2)
    (D : ℕ → ℕ) (hd : ∀ n, (D n : ℚ) * z n = 1)
    (hi : ∀ s n, IsIntegral ℤ ((D n : ℚ) * Y s n))
    (g : σ → ℕ → ℝ) (hg : ∀ i n, HasSum (terms (F i) (z n)) (g i n))
    (α : ℝ) (ha : ∀ n, ∑ i, (Y i n : ℝ) * g i n = α) (hn : ∀ q : ℚ, α ≠ q) :
    Transcendental ℚ α := by
  intro halg
  let E := IntermediateField.adjoin ℚ ({α} : Set ℝ)
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  exact no_algebraic_value p hp F hF o ho hs z hinj hz ht Y hy D hd hi g hg
    (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : E) ha hn

end AutomaticDecimalTranscendence
