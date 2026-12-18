/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The roots-of-unity partial fraction identity and both identities of Lemma 9 are proved in
`MathlibExt.Combinatorics.Enumerative.CompositionsOddParts`, which this module re-exports.
-/

module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.CompositionsOddParts
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generating functions for circular compositions

A cut set is represented by a linear composition and an offset within the unique
part that contains the marked vertex. Its size weights the coefficient of the
formal derivative, while the remaining part count is selected by a residue class.
For linear compositions with allowed part sizes in `A` and `q < m`, the same residue-class
series enumerates positive tuples directly, including the empty tuple when `q = 0`.
For length modulo two, factoring the residue series gives the ordinary and circular parity
formulas. Marking the cut reverses the sign in the circular formula (Bowman, Corollary 6).

## References

* Joshua P. Bowman, *Compositions with an Odd Number of Parts, and Other Congruences*,
  Journal of Integer Sequences 27 (2024), Article 24.3.6, pp. 1–38,
  Theorem 3 (p. 9), with the linear formula and its proof on p. 9 and the circular
  proof on pp. 9–10. https://cs.uwaterloo.ca/journals/JIS/VOL27/Bowman/bowman4.pdf
-/

namespace MetaMathlibExt

open scoped ENat

@[expose] public section

/-- The generating function `j^M(x) = ∑_{n ≥ 1} i(M; n) xⁿ` of the multiplicity sequence of the
multiset `ℕ_[μ]`, over `ℚ`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 2 (`jis-2024-24.3.6-thm-3`). -/
public noncomputable def partSeries (μ : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun a => if a = 0 then 0 else (μ a : ℚ)

end

-- Cut positions are the translated boundaries of the linear part. The remaining
-- circular part is the one whose interior contains the origin.
private def circularCutAt {r : ℕ} (j : ℕ) (c : Composition r) (i : Fin (c.length + 1)) : ℕ :=
  j + c.sizeUpTo i

private theorem strictMono_circularCutAt {r : ℕ} (j : ℕ) (c : Composition r) :
    StrictMono (circularCutAt j c) := by
  intro i l hil
  have h : c.sizeUpTo i < c.sizeUpTo l := c.boundary.strictMono hil
  exact Nat.add_lt_add_left h j

private noncomputable def circularCuts {r : ℕ} (j : ℕ) (c : Composition r) : Finset ℕ :=
  Finset.univ.map ⟨circularCutAt j c, (strictMono_circularCutAt j c).injective⟩

private theorem mem_circularCuts {r j s : ℕ} {c : Composition r} :
    s ∈ circularCuts j c ↔ ∃ i : Fin (c.length + 1), circularCutAt j c i = s := by
  simp [circularCuts]

private theorem card_circularCuts {r : ℕ} (j : ℕ) (c : Composition r) :
    (circularCuts j c).card = c.length + 1 := by
  simp [circularCuts]

private theorem circularCutAt_zero {r : ℕ} (j : ℕ) (c : Composition r) :
    circularCutAt j c 0 = j := by
  simp [circularCutAt]

private theorem circularCutAt_last {r : ℕ} (j : ℕ) (c : Composition r) :
    circularCutAt j c (Fin.last c.length) = j + r := by
  simp [circularCutAt]

private theorem circularCuts_left_mem {r : ℕ} (j : ℕ) (c : Composition r) :
    j ∈ circularCuts j c :=
  mem_circularCuts.mpr ⟨0, circularCutAt_zero j c⟩

private theorem circularCuts_right_mem {r : ℕ} (j : ℕ) (c : Composition r) :
    j + r ∈ circularCuts j c :=
  mem_circularCuts.mpr ⟨Fin.last c.length, circularCutAt_last j c⟩

private theorem circularCuts_bounds {r j s : ℕ} {c : Composition r}
    (hs : s ∈ circularCuts j c) : j ≤ s ∧ s ≤ j + r := by
  obtain ⟨i, rfl⟩ := mem_circularCuts.mp hs
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (c.sizeUpTo_le i) _⟩

private theorem circularCuts_subset {n a : ℕ} (ha : a ≤ n) (j : Fin a)
    (c : Composition (n - a)) : circularCuts j c ⊆ Finset.range n := by
  intro s hs
  have hb := (circularCuts_bounds hs).2
  have hj := j.isLt
  exact Finset.mem_range.mpr (by omega)

-- The finite set of cut positions with both endpoints determines the composition.
private theorem circularCuts_injective {r : ℕ} (j : ℕ) :
    Function.Injective (circularCuts (r := r) j) := by
  intro c d h
  have hset : c.boundaries = d.boundaries := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hz
      have hs : j + (z : ℕ) ∈ circularCuts j c := by
        refine mem_circularCuts.mpr ⟨i, ?_⟩
        exact congrArg (fun a : Fin (r + 1) => j + (a : ℕ)) hi
      obtain ⟨l, hl⟩ := mem_circularCuts.mp (h ▸ hs)
      exact Finset.mem_map.mpr ⟨l, Finset.mem_univ _, Fin.ext (Nat.add_left_cancel hl)⟩
    · intro hz
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hz
      have hs : j + (z : ℕ) ∈ circularCuts j d := by
        refine mem_circularCuts.mpr ⟨i, ?_⟩
        exact congrArg (fun a : Fin (r + 1) => j + (a : ℕ)) hi
      obtain ⟨l, hl⟩ := mem_circularCuts.mp (h.symm ▸ hs)
      exact Finset.mem_map.mpr ⟨l, Finset.mem_univ _, Fin.ext (Nat.add_left_cancel hl)⟩
  apply (compositionEquiv r).injective
  ext1
  exact hset

-- Private combinatorial bridge from the cut positions to the public least-distance definition.

private theorem circularPartSize_of_least {n s g : ℕ} {S : Finset ℕ}
    (hg₁ : 1 ≤ g) (hg₂ : g ≤ n) (hmem : (s + g) % n ∈ S)
    (hmin : ∀ d, 1 ≤ d → d ≤ n → (s + d) % n ∈ S → g ≤ d) :
    circularPartSize n S s = g := by
  let T := (Finset.Icc 1 n).filter fun d => (s + d) % n ∈ S
  have hg : g ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg₁, hg₂⟩, hmem⟩
  have hm : T.min' ⟨g, hg⟩ = g := by
    apply (Finset.min'_eq_iff T ⟨g, hg⟩ g).mpr
    refine ⟨hg, ?_⟩
    intro d hd
    obtain ⟨⟨h₁, h₂⟩, hs⟩ := (Finset.mem_filter.mp hd).imp Finset.mem_Icc.mp id
    exact hmin d h₁ h₂ hs
  rw [circularPartSize_eq_min]
  change T.min.untopD 0 = g
  rw [← Finset.coe_min' ⟨g, hg⟩, hm]
  rfl

private theorem circularPartSize_inner {n a : ℕ} (ha : a ≤ n) (j : Fin a)
    (c : Composition (n - a)) (i : Fin c.length) :
    circularPartSize n (circularCuts j c) (circularCutAt j c i.castSucc) = c.blocksFun i := by
  have hsum : circularCutAt j c i.castSucc + c.blocksFun i = circularCutAt j c i.succ := by
    simp only [circularCutAt, Fin.val_castSucc, Fin.val_succ, c.sizeUpTo_succ' i, Nat.add_assoc]
  have hn (l : Fin (c.length + 1)) : circularCutAt j c l < n := by
    exact Finset.mem_range.mp (circularCuts_subset ha j c (mem_circularCuts.mpr ⟨l, rfl⟩))
  have hg : 1 ≤ c.blocksFun i := c.one_le_blocksFun i
  refine circularPartSize_of_least hg (by have := hn i.succ; omega) ?_ ?_
  · rw [hsum, Nat.mod_eq_of_lt (hn i.succ)]
    exact mem_circularCuts.mpr ⟨i.succ, rfl⟩
  · intro d hd _ hs
    by_contra! h
    have hlt : circularCutAt j c i.castSucc + d < n := by have := hn i.succ; omega
    rw [Nat.mod_eq_of_lt hlt] at hs
    obtain ⟨l, hl⟩ := mem_circularCuts.mp hs
    have hi : i.castSucc < l := by
      contrapose! hd
      have hb := (strictMono_circularCutAt (j : ℕ) c).monotone hd
      omega
    have hj : i.succ ≤ l := by
      change (i : ℕ) + 1 ≤ (l : ℕ)
      exact Nat.succ_le_of_lt hi
    have hx := (strictMono_circularCutAt (j : ℕ) c).monotone hj
    omega

private theorem circularPartSize_wrap {n a : ℕ} (ha : a ≤ n) (j : Fin a)
    (c : Composition (n - a)) :
    circularPartSize n (circularCuts j c) (circularCutAt j c (Fin.last c.length)) = a := by
  have hj : (j : ℕ) < a := j.isLt
  have hn : (j : ℕ) < n := lt_of_lt_of_le hj ha
  rw [circularCutAt_last]
  refine circularPartSize_of_least (by omega) ha ?_ ?_
  · rw [show (j : ℕ) + (n - a) + a = j + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hn]
    exact circularCuts_left_mem j c
  · intro d hd _ hm
    by_contra! hx
    let s := (j : ℕ) + (n - a) + d
    change s % n ∈ circularCuts j c at hm
    rcases lt_or_ge s n with hs | hs
    · have hmem := circularCuts_bounds hm
      rw [Nat.mod_eq_of_lt hs] at hmem
      dsimp only [s] at hmem hs
      omega
    · have hsub : s - n < (j : ℕ) := by dsimp [s]; omega
      have hmem := (circularCuts_bounds hm).1
      rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (hsub.trans hn)] at hmem
      omega

-- The minimum cut is the offset in the wrap part. Translate its interval of
-- cuts back to a composition with both endpoints fixed.
private theorem circularCuts_surjective {n : ℕ} {S : Finset ℕ}
    (hS : S.Nonempty) (hr : S ⊆ Finset.range n) :
    ∃ a ∈ Finset.Icc 1 n, ∃ j : Fin a, ∃ c : Composition (n - a), circularCuts j c = S := by
  classical
  let l := S.min' hS
  let u := S.max' hS
  have hl : l ∈ S := Finset.min'_mem S hS
  have hu : u ∈ S := Finset.max'_mem S hS
  have hlu : l ≤ u := Finset.min'_le S u hu
  have hun : u < n := Finset.mem_range.mp (hr hu)
  let a := n - (u - l)
  have hla : l < a := by dsimp [a]; omega
  have han : a ≤ n := Nat.sub_le _ _
  have hh : n - a = u - l := by dsimp [a]; omega
  let j : Fin a := ⟨l, hla⟩
  let emb : {s // s ∈ S} → Fin (n - a + 1) := fun s =>
    ⟨s.val - l, by have hs := Finset.le_max' S s.val s.property; omega⟩
  let B := S.attach.image emb
  have B0 : (0 : Fin (n - a + 1)) ∈ B := by
    apply Finset.mem_image.mpr
    exact ⟨⟨l, hl⟩, Finset.mem_attach _ _, Fin.ext (Nat.sub_self l)⟩
  have Bn : Fin.last (n - a) ∈ B := by
    apply Finset.mem_image.mpr
    exact ⟨⟨u, hu⟩, Finset.mem_attach _ _, Fin.ext hh.symm⟩
  let d : CompositionAsSet (n - a) := ⟨B, B0, Bn⟩
  let c := d.toComposition
  have hc : c.boundaries = B := d.toComposition_boundaries
  refine ⟨a, Finset.mem_Icc.mpr ⟨by omega, han⟩, j, c, ?_⟩
  ext s
  constructor
  · intro hs
    obtain ⟨i, hi⟩ := mem_circularCuts.mp hs
    have hb : c.boundary i ∈ c.boundaries := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [hc] at hb
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hb
    have hle : l ≤ t.val := Finset.min'_le S t.val t.property
    have he : t.val - l = c.sizeUpTo i := congrArg Fin.val ht
    have h' : (j : ℕ) + c.sizeUpTo i = s := hi
    change l + c.sizeUpTo i = s at h'
    have hs' : s = t.val := by omega
    rw [hs']
    exact t.property
  · intro hs
    have hB : emb ⟨s, hs⟩ ∈ B := Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩
    rw [← hc] at hB
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hB
    have hEq : c.sizeUpTo i = s - l := congrArg Fin.val hi
    have hle : l ≤ s := Finset.min'_le S s hs
    apply mem_circularCuts.mpr
    refine ⟨i, ?_⟩
    change l + c.sizeUpTo i = s
    omega

private theorem circularCuts_eq_data {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (j : Fin a) (k : Fin b) (c : Composition (n - a)) (d : Composition (n - b))
    (h : circularCuts j c = circularCuts k d) :
    (⟨a, (j, c)⟩ : Σ a : ℕ, Fin a × Composition (n - a)) = ⟨b, (k, d)⟩ := by
  have h₁ := (circularCuts_bounds (h ▸ circularCuts_left_mem j c)).1
  have h₂ := (circularCuts_bounds (h.symm ▸ circularCuts_left_mem k d)).1
  have he : (j : ℕ) = k := le_antisymm h₂ h₁
  have h₃ := (circularCuts_bounds (h ▸ circularCuts_right_mem j c)).2
  have h₄ := (circularCuts_bounds (h.symm ▸ circularCuts_right_mem k d)).2
  have hab : a = b := by omega
  subst b
  have hk : j = k := Fin.ext he
  subst k
  have hcd := circularCuts_injective (j : ℕ) h
  subst d
  rfl

private theorem prod_circularPartSize {n a : ℕ} (μ : ℕ → ℕ) (ha : a ≤ n)
    (j : Fin a) (c : Composition (n - a)) :
    (∏ s ∈ circularCuts j c, μ (circularPartSize n (circularCuts j c) s)) =
      (∏ i : Fin c.length, μ (c.blocksFun i)) * μ a := by
  conv_lhs =>
    rw [show circularCuts j c = Finset.univ.map
      ⟨circularCutAt j c, (strictMono_circularCutAt j c).injective⟩ by rfl]
  rw [Finset.prod_map, Fin.prod_univ_castSucc]
  change (∏ i : Fin c.length,
    μ (circularPartSize n (circularCuts j c) (circularCutAt j c i.castSucc))) *
      μ (circularPartSize n (circularCuts j c) (circularCutAt j c (Fin.last c.length))) = _
  simp only [circularPartSize_wrap ha j c, circularPartSize_inner ha j c]

-- The circular count is the weighted convolution of the wrap part and the remaining line.
private theorem succ_mod_eq_iff {m q : ℕ} (hq : q < m) (k : ℕ) :
    (k + 1) % m = q ↔ k % m = (if q = 0 then m - 1 else q - 1) := by
  have hm : 0 < m := by omega
  have hk := Nat.mod_lt k hm
  rw [← Nat.mod_add_mod]
  by_cases h : k % m + 1 = m
  · rw [h, Nat.mod_self]
    split <;> omega
  · rw [Nat.mod_eq_of_lt (by omega : k % m + 1 < m)]
    split <;> omega

private noncomputable def linearWeight (μ : ℕ → ℕ) (m r n : ℕ) : ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c : Composition n => c.length % m = r),
    ∏ i : Fin c.length, μ (c.blocksFun i)

private theorem circularCount_conv (μ : ℕ → ℕ) {m q : ℕ} (hq : q < m) (n : ℕ) :
    circularCompositionCountMod μ m q n =
      ∑ a ∈ Finset.Icc 1 n,
        (a * μ a) * linearWeight μ m (if q = 0 then m - 1 else q - 1) (n - a) := by
  classical
  let r := if q = 0 then m - 1 else q - 1
  let cs (a : ℕ) := (Finset.univ : Finset (Composition (n - a))).filter
    (fun c => c.length % m = r)
  have hrq : q % m = q := Nat.mod_eq_of_lt hq
  rw [circularCompositionCountMod_eq_sum]
  symm
  change (∑ a ∈ Finset.Icc 1 n, (a * μ a) * linearWeight μ m r (n - a)) = _
  have hassoc (a : ℕ) : (a * μ a) * linearWeight μ m r (n - a) =
      ∑ p ∈ (Finset.univ : Finset (Fin a)) ×ˢ cs a,
        (∏ i : Fin p.2.length, μ (p.2.blocksFun i)) * μ a := by
    let W : ℕ := ∑ c ∈ cs a, ∏ i : Fin c.length, μ (c.blocksFun i)
    change (a * μ a) * W = _
    rw [Finset.sum_product]
    have hs : (∑ c ∈ cs a, (∏ i : Fin c.length, μ (c.blocksFun i)) * μ a) = W * μ a := by
      rw [Finset.sum_mul]
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    ac_rfl
  simp only [hassoc]
  rw [Finset.sum_sigma' (Finset.Icc 1 n) (fun a => (Finset.univ : Finset (Fin a)) ×ˢ cs a)
    (fun a p => (∏ i : Fin p.2.length, μ (p.2.blocksFun i)) * μ a)]
  refine Finset.sum_bij (fun p _ => circularCuts p.2.1 p.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨a, j, c⟩ hp
    obtain ⟨ha, hc⟩ := Finset.mem_sigma.mp hp
    have hle := (Finset.mem_Icc.mp ha).2
    have hcr : c.length % m = r := (Finset.mem_filter.mp (Finset.mem_product.mp hc).2).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (circularCuts_subset hle j c),
      ⟨j, circularCuts_left_mem j c⟩, by
        rw [card_circularCuts, hrq]
        exact (succ_mod_eq_iff hq _).mpr hcr⟩
  · rintro ⟨a, j, c⟩ hp ⟨b, k, d⟩ hp' e
    exact circularCuts_eq_data (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).2
      (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp').1).2 j k c d e
  · intro S hS
    obtain ⟨hs, hn, hqS⟩ := Finset.mem_filter.mp hS
    obtain ⟨a, ha, j, c, rfl⟩ := circularCuts_surjective hn (Finset.mem_powerset.mp hs)
    rw [card_circularCuts, hrq] at hqS
    exact ⟨⟨a, (j, c)⟩, Finset.mem_sigma.mpr ⟨ha, Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (succ_mod_eq_iff hq _).mp hqS⟩⟩⟩, rfl⟩
  · rintro ⟨a, j, c⟩ hp
    rw [prod_circularPartSize μ (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).2 j c]

-- Linear coefficient bridge: finitely supported exponents, positive tuples, and compositions.

-- Coefficients of the part series, obtained from its defining `PowerSeries.mk`.
public theorem coeff_partSeries (μ : ℕ → ℕ) (d : ℕ) :
    PowerSeries.coeff d (partSeries μ) = if d = 0 then 0 else (μ d : ℚ) := by
  simp [partSeries]

private theorem coeff_power_partSeries (μ : ℕ → ℕ) (k n : ℕ) :
    PowerSeries.coeff n (partSeries μ ^ k) =
      ∑ v ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun v => ∀ i, 0 < v i),
        ∏ i, (μ (v i) : ℚ) := by
  classical
  rw [PowerSeries.coeff_pow]
  let tuples := Finset.Nat.antidiagonalTuple k n
  calc
    _ = ∑ v ∈ tuples, ∏ i, PowerSeries.coeff (v i) (partSeries μ) := by
      refine Finset.sum_bij (fun l _ (i : Fin k) => l i) ?_ ?_ ?_ ?_
      · intro l hl
        apply Finset.Nat.mem_antidiagonalTuple.mpr
        simpa only [← Finset.sum_range] using (Finset.mem_finsuppAntidiag.mp hl).1
      · intro l hl l' hl' h
        ext i
        by_cases hi : i < k
        · exact congrFun h ⟨i, hi⟩
        · have hz {p : ℕ →₀ ℕ} (hp : p ∈ Finset.finsuppAntidiag (Finset.range k) n) : p i = 0 :=
            Finsupp.notMem_support_iff.mp fun hs => hi (Finset.mem_range.mp
              ((Finset.mem_finsuppAntidiag.mp hp).2 hs))
          rw [hz hl, hz hl']
      · intro v hv
        let f (i : ℕ) := if hi : i < k then v ⟨i, hi⟩ else 0
        have hf (i : ℕ) (hi : f i ≠ 0) : i ∈ Finset.range k := by
          apply Finset.mem_range.mpr
          by_contra! h
          simp [f, Nat.not_lt_of_ge h] at hi
        let F : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range k) f hf
        refine ⟨F, Finset.mem_finsuppAntidiag.mpr ⟨?_, Finsupp.support_onFinset_subset⟩, ?_⟩
        · rw [Finset.sum_range]
          simpa [F, f] using Finset.Nat.mem_antidiagonalTuple.mp hv
        · funext i
          simp [F, f, i.isLt]
      · intro l _
        exact Finset.prod_range (fun i => PowerSeries.coeff (l i) (partSeries μ))
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : ∀ i, 0 < v i
      · rw [ite_eq_left h]
        apply Finset.prod_congr rfl
        intro i _
        rw [coeff_partSeries, ite_eq_right (Nat.ne_of_gt (h i))]
      · rw [ite_eq_right h]
        obtain ⟨i, hi⟩ := not_forall.mp h
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [coeff_partSeries, show v i = 0 by omega]

private theorem blocksWeight_eq_list (μ : ℕ → ℕ) {n : ℕ} (c : Composition n) :
    (∏ i : Fin c.length, (μ (c.blocksFun i) : ℚ)) = (c.blocks.map fun x => (μ x : ℚ)).prod := by
  conv_rhs => rw [← c.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
  rfl

private theorem coeff_power_eq_compositions (μ : ℕ → ℕ) (k n : ℕ) :
    PowerSeries.coeff n (partSeries μ ^ k) =
      ∑ c ∈ Finset.univ.filter (fun c : Composition n => c.length = k),
        ∏ i : Fin c.length, (μ (c.blocksFun i) : ℚ) := by
  classical
  rw [coeff_power_partSeries]
  let toComp (v : Fin k → ℕ)
      (hv : v ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun c => ∀ i, 0 < c i)) :
      Composition n :=
    ⟨List.ofFn v, List.forall_mem_ofFn_iff.mpr (Finset.mem_filter.mp hv).2 _, by
      rw [List.sum_ofFn]
      exact Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp hv).1⟩
  refine Finset.sum_bij toComp ?_ ?_ ?_ ?_
  · intro v hv
    exact (Finset.mem_filter_univ _).mpr List.length_ofFn
  · intro v hv w hw h
    exact List.ofFn_injective (congrArg Composition.blocks h)
  · intro c hc
    have hlen : c.length = k := (Finset.mem_filter.mp hc).2
    subst k
    refine ⟨c.blocksFun, Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr
      c.sum_blocksFun, c.one_le_blocksFun⟩, ?_⟩
    exact Composition.ext c.ofFn_blocksFun
  · intro v hv
    rw [blocksWeight_eq_list]
    change _ = ((List.ofFn v).map fun x => (μ x : ℚ)).prod
    simp [List.map_ofFn, List.prod_ofFn]

-- Formal series for the linear residue classes. Substitution is justified by zero constant term.
public noncomputable def linearSeries (μ : ℕ → ℕ) (m r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (linearWeight μ m r n : ℚ)

private noncomputable def residueSeries (m r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k % m = r then 1 else 0

private theorem constantCoeff_partSeries (μ : ℕ → ℕ) :
    (partSeries μ).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_partSeries]
  simp

private theorem le_order_power_partSeries (μ : ℕ → ℕ) (n k : ℕ) (hk : n < k) :
    PowerSeries.coeff n (partSeries μ ^ k) = 0 := by
  apply PowerSeries.coeff_of_lt_order
  exact (show (n : ℕ∞) < k by exact_mod_cast hk).trans_le
    (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k (constantCoeff_partSeries μ))

private theorem linearWeight_eq_sum_powers (μ : ℕ → ℕ) (m r n : ℕ) :
    (linearWeight μ m r n : ℚ) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = r),
        PowerSeries.coeff n (partSeries μ ^ k) := by
  classical
  simp_rw [coeff_power_eq_compositions]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  unfold linearWeight
  simp only [Nat.cast_sum, Nat.cast_prod]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext c
  simp [Finset.mem_range]

private theorem linearSeries_subst (μ : ℕ → ℕ) (m r : ℕ) :
    linearSeries μ m r = (residueSeries m r).subst (partSeries μ) := by
  classical
  have hg := PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_partSeries μ)
  apply PowerSeries.ext
  intro n
  rw [linearSeries, PowerSeries.coeff_mk, linearWeight_eq_sum_powers,
    PowerSeries.coeff_subst' hg]
  have hsub : Function.support
      (fun k : ℕ => PowerSeries.coeff k (residueSeries m r) •
        PowerSeries.coeff n (partSeries μ ^ k)) ⊆ (Finset.range (n + 1) : Set ℕ) := by
    intro k hk
    by_contra h
    have hn' : ¬ k < n + 1 := fun hlt => h (Finset.mem_range.mpr hlt)
    have hkn : n < k := by omega
    exact (Function.mem_support.mp hk) (by simp [le_order_power_partSeries μ n k hkn])
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k % m = r <;> simp [hk, residueSeries]

private theorem residueSeries_mul (m r : ℕ) (hr : r < m) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) * residueSeries m r = PowerSeries.X ^ r := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
  by_cases hn : m ≤ n
  · rw [ite_eq_left hn]
    have hnr : n ≠ r := by omega
    simp [residueSeries, Nat.mod_eq_sub_mod hn, hnr]
  · have hn' : n < m := Nat.lt_of_not_ge hn
    simp [residueSeries, hn, Nat.mod_eq_of_lt hn']

-- The linear residue series in closed form, `j^r (1 - j^m)⁻¹`, for any multiplicity function.
public theorem linearSeries_eq (μ : ℕ → ℕ) {m r : ℕ} (hr : r < m) :
    linearSeries μ m r = partSeries μ ^ r * (1 - partSeries μ ^ m)⁻¹ := by
  have hm : m ≠ 0 := by omega
  have hg := PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_partSeries μ)
  let F : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := PowerSeries.substAlgHom hg
  have hFX : F PowerSeries.X = partSeries μ := PowerSeries.substAlgHom_X hg
  have hFR : F (residueSeries m r) = (residueSeries m r).subst (partSeries μ) :=
    congrFun (PowerSeries.coe_substAlgHom hg) _
  have h := congrArg F (residueSeries_mul m r hr)
  rw [map_mul, map_sub, map_one, map_pow, hFX, map_pow, hFX, hFR] at h
  rw [← linearSeries_subst] at h
  have hunit : PowerSeries.constantCoeff (1 - partSeries μ ^ m) ≠ 0 := by
    simp [constantCoeff_partSeries, zero_pow hm]
  calc
    _ = ((1 - partSeries μ ^ m)⁻¹ * (1 - partSeries μ ^ m)) * linearSeries μ m r := by
      rw [PowerSeries.inv_mul_cancel _ hunit, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_comm]

private theorem coeff_wrapSeries (μ : ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative (R := ℚ) (partSeries μ)) =
      ((n * μ n : ℕ) : ℚ) := by
  cases n with
  | zero => simp
  | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_partSeries]
      simp [mul_comm]

-- The circular series is the pointed part series times a linear residue series, for any `μ`.
public theorem circularSeries_linear (μ : ℕ → ℕ) {m q : ℕ} (hq : q < m) :
    PowerSeries.mk (fun n => (circularCompositionCountMod μ m q n : ℚ)) =
      (PowerSeries.X * PowerSeries.derivative (R := ℚ) (partSeries μ)) *
        linearSeries μ m (if q = 0 then m - 1 else q - 1) := by
  classical
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk, circularCount_conv μ hq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Nat.cast_sum, Nat.cast_mul, coeff_wrapSeries, linearSeries, PowerSeries.coeff_mk]
  apply Finset.sum_subset
  · intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ha).2)
  · intro a ha hn
    have hz : a = 0 := by
      have hl := Finset.mem_range.mp ha
      rw [Finset.mem_Icc] at hn
      omega
    simp [hz]

/-- Theorem 3 (circular compositions): for `A ⊆ ℕ`, `m ≥ 1` and `0 ≤ q < m`,
`∑ c(A, m, q; n) xⁿ = x (j^A(x))^e (d/dx j^A(x)) / (1 - (j^A(x))^m)` with `e = m - 1` if `q = 0`
and `e = q - 1` if `q ≠ 0`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 3 (`jis-2024-24.3.6-thm-3`). -/
public theorem circularCompositionCountMod_generatingFunction (A : Set ℕ)
    [DecidablePred (· ∈ A)] {m q : ℕ} (hq : q < m) :
    PowerSeries.mk (fun n => (circularCompositionCountMod (setMultiplicity A) m q n : ℚ))
      = PowerSeries.X * partSeries (setMultiplicity A) ^ (if q = 0 then m - 1 else q - 1)
          * PowerSeries.derivative (R := ℚ) (partSeries (setMultiplicity A))
          * (1 - partSeries (setMultiplicity A) ^ m)⁻¹ := by
  have hr : (if q = 0 then m - 1 else q - 1) < m := by split <;> omega
  rw [circularSeries_linear (setMultiplicity A) hq, linearSeries_eq (setMultiplicity A) hr]
  ac_rfl

/-! ## Even and odd lengths -/

private theorem bowman_half_pair {t a b : PowerSeries ℚ} (h : a + b = t + t) :
    t = (1 / 2 : ℚ) • a + (1 / 2 : ℚ) • b := by
  rw [← smul_add, h, ← two_smul ℚ, smul_smul]
  norm_num

private theorem bowman_factor_pair (J U V W : PowerSeries ℚ)
    (hU : (1 - J) * U = 1) (hV : (1 + J) * V = 1)
    (hW : (1 - J ^ 2) * W = 1) :
    U = (1 + J) * W ∧ V = (1 - J) * W := by
  constructor
  · calc
      U = U * ((1 - J ^ 2) * W) := by rw [hW, mul_one]
      _ = ((1 - J) * U) * ((1 + J) * W) := by ring
      _ = _ := by rw [hU, one_mul]
  · calc
      V = V * ((1 - J ^ 2) * W) := by rw [hW, mul_one]
      _ = ((1 + J) * V) * ((1 - J) * W) := by ring
      _ = _ := by rw [hV, one_mul]

-- The linear generating function of Theorem 3 for any multiplicity function `μ`.
public theorem bowman_ordinary_residue (μ : ℕ → ℕ) {m r : ℕ} (hr : r < m) :
    PowerSeries.mk (fun n => (compositionCountMod μ m r n : ℚ)) =
      partSeries μ ^ r * (1 - partSeries μ ^ m)⁻¹ := by
  rw [← linearSeries_eq μ hr]
  ext n : 1
  simp only [linearSeries, PowerSeries.coeff_mk, linearWeight_eq_sum_powers,
    coeff_power_partSeries, compositionCountMod_eq_sum, Nat.mod_eq_of_lt hr,
    Nat.cast_sum, Nat.cast_prod]

/-- Theorem 3 (linear compositions): for `A ⊆ ℕ`, `m ≥ 1` and `0 ≤ q < m`,
`∑ b(A, m, q; n) xⁿ = (j^A(x))^q / (1 - (j^A(x))^m)`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 3 (`jis-2024-24.3.6-thm-3`). -/
public theorem compositionCountMod_generatingFunction (A : Set ℕ) [DecidablePred (· ∈ A)]
    {m q : ℕ} (hq : q < m) :
    PowerSeries.mk (fun n => (compositionCountMod (setMultiplicity A) m q n : ℚ))
      = partSeries (setMultiplicity A) ^ q * (1 - partSeries (setMultiplicity A) ^ m)⁻¹ :=
  bowman_ordinary_residue (setMultiplicity A) hq

private theorem bowman_inv_right (P : PowerSeries ℚ) (h : P.constantCoeff = 1) :
    P * P⁻¹ = 1 := by
  have hn : P.constantCoeff ≠ 0 := by rw [h]; norm_num
  rw [mul_comm]
  exact PowerSeries.inv_mul_cancel P hn

/-- Corollary 6 (linear and circular parts): for `A ⊆ ℕ` and `q ∈ {0, 1}`,
`f^A_{2,q} = f^A/2 + (1/2)(-1)^q/(1 + j^A)` and
`g^A_{2,q} = g^A/2 + (1/2)(-1)^{q+1} x (d/dx j^A)/(1 + j^A)`, with `f^A = 1/(1 - j^A)` and
`g^A = x (d/dx j^A)/(1 - j^A)`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Corollary 6 (`jis-2024-24.3.6-cor-6`). -/
public theorem compositionCountMod_two_generatingFunctions (A : Set ℕ)
    [DecidablePred (· ∈ A)] {q : ℕ} (hq : q < 2) :
    PowerSeries.mk (fun n => (compositionCountMod (setMultiplicity A) 2 q n : ℚ))
        = (1 / 2 : ℚ) • (1 - partSeries (setMultiplicity A))⁻¹
          + (1 / 2 : ℚ) • ((-1) ^ q * (1 + partSeries (setMultiplicity A))⁻¹) ∧
      PowerSeries.mk (fun n => (circularCompositionCountMod (setMultiplicity A) 2 q n : ℚ))
        = (1 / 2 : ℚ) • (PowerSeries.X * PowerSeries.derivative (R := ℚ)
            (partSeries (setMultiplicity A))
              * (1 - partSeries (setMultiplicity A))⁻¹)
          + (1 / 2 : ℚ) • ((-1) ^ (q + 1) * PowerSeries.X
              * PowerSeries.derivative (R := ℚ) (partSeries (setMultiplicity A))
              * (1 + partSeries (setMultiplicity A))⁻¹) := by
  let J := partSeries (setMultiplicity A)
  have hJ : J.constantCoeff = 0 := constantCoeff_partSeries _
  have hU := bowman_inv_right (1 - J) (by simp [hJ])
  have hV := bowman_inv_right (1 + J) (by simp [hJ])
  have hW := bowman_inv_right (1 - J ^ 2) (by simp [hJ])
  obtain ⟨h₁, h₂⟩ := bowman_factor_pair J _ _ _ hU hV hW
  constructor
  · rw [bowman_ordinary_residue _ hq, h₁, h₂]
    apply bowman_half_pair
    interval_cases q <;> dsimp only [J] <;> norm_num <;> ring
  · rw [circularCompositionCountMod_generatingFunction A hq, h₁, h₂]
    apply bowman_half_pair
    interval_cases q <;> dsimp only [J] <;> norm_num <;> ring

end MetaMathlibExt
