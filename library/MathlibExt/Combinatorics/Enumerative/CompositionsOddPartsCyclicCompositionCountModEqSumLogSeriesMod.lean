/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Combinatorics.Enumerative.CircularCompositionGeneratingFunction
import all MathlibExt.Combinatorics.Enumerative.CircularCompositionGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.CompositionsOddParts
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Cyclic compositions with a part count in a residue class

Counts cyclic compositions by Burnside's lemma for the rotation action on colored compositions:
a composition fixed by a rotation is a repetition of a shorter one, and grouping rotations by
their order gives Bowman's formula for cyclic compositions with a number of parts congruent to
`q` modulo `m`.

Source: Joshua P. Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6, Theorem 3.
-/

namespace MetaMathlibExt

@[expose] public section

/-- `d(ℕ_[μ], m, q; n)`: the number of cyclic compositions of `n` with parts in `ℕ_[μ]` whose
number of parts is congruent to `q` modulo `m`: classes of nonempty colored compositions
(lists of pairs `(part, color)` with `color < μ part`) under cyclic rotation of the terms.
The paper's convention `d(A; 0) = 0` holds because the empty composition is excluded.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 3 (`jis-2024-24.3.6-thm-3`). -/
public def cyclicCompositionCountMod (μ : ℕ → ℕ) (m q n : ℕ) : ℕ :=
  (((Finset.range n).filter fun k => (k + 1) % m = q % m).biUnion fun k =>
    ((Finset.Nat.antidiagonalTuple (k + 1) n).filter fun c => ∀ i, 0 < c i).biUnion fun c =>
      (Fintype.piFinset fun i => Finset.range (μ (c i))).image fun col =>
        ((List.ofFn fun i => (c i, col i) : List (ℕ × ℕ)) : Cycle (ℕ × ℕ))).card

/-- The series `L_{m,s}(y) = ∑_{r ≥ 1, r ≡ s (mod m)} yʳ / r` (for any natural `s`; only
`s % m` matters). For `s = 0` this is the expansion
`(1/m) log (1/(1 - y^m)) = ∑_{k ≥ 1} y^{km}/(km)`, and for `1 ≤ s ≤ m - 1` the expansion
`∫₀^y u^{s-1}/(1 - u^m) du = ∑_{k ≥ 0} y^{s+km}/(s+km)`, as recorded in the paper's remark
after Theorem 3.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 3 (`jis-2024-24.3.6-thm-3`). -/
public noncomputable def logSeriesMod (m s : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun r => if r ≠ 0 ∧ r % m = s % m then (r : ℚ)⁻¹ else 0

/-- Coefficient of `logSeriesMod`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 3 (`jis-2024-24.3.6-thm-3`). -/
public theorem coeff_logSeriesMod (m s r : ℕ) :
    PowerSeries.coeff r (logSeriesMod m s) = if r ≠ 0 ∧ r % m = s % m then (r : ℚ)⁻¹ else 0 := by
  simp [logSeriesMod]

end

open PowerSeries

/-! ### Colored compositions as lists -/

-- The colored compositions of `n` with `ℓ` parts, as lists of pairs `(part, color)`.
private def colorLists (μ : ℕ → ℕ) (ℓ n : ℕ) : Finset (List (ℕ × ℕ)) :=
  ((Finset.Nat.antidiagonalTuple ℓ n).filter fun c => ∀ i, 0 < c i).biUnion fun c =>
    (Fintype.piFinset fun i => Finset.range (μ (c i))).image fun col =>
      List.ofFn fun i => (c i, col i)

private theorem mem_colorLists {μ : ℕ → ℕ} {ℓ n : ℕ} {l : List (ℕ × ℕ)} :
    l ∈ colorLists μ ℓ n ↔
      l.length = ℓ ∧ (∀ x ∈ l, 0 < x.1 ∧ x.2 < μ x.1) ∧ (l.map Prod.fst).sum = n := by
  constructor
  · intro h
    simp only [colorLists, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
      Fintype.mem_piFinset, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple] at h
    obtain ⟨c, ⟨hc, hpos⟩, col, hcol, rfl⟩ := h
    refine ⟨List.length_ofFn, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨hpos i, hcol i⟩
    · simp [List.map_ofFn, List.sum_ofFn, ← hc]
  · rintro ⟨rfl, hval, hsum⟩
    simp only [colorLists, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
      Fintype.mem_piFinset, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨fun i => (l.get i).1, ⟨?_, fun i => (hval _ (List.get_mem _ _)).1⟩,
      fun i => (l.get i).2, fun i => (hval _ (List.get_mem _ _)).2, ?_⟩
    · rw [← hsum, ← List.sum_ofFn]
      congr 1
      conv_rhs => rw [← List.ofFn_get l]
      rw [List.map_ofFn]
      rfl
    · exact List.ofFn_get l

private theorem card_colorLists_eq_sum (μ : ℕ → ℕ) (ℓ n : ℕ) :
    (colorLists μ ℓ n).card =
      ∑ c ∈ (Finset.Nat.antidiagonalTuple ℓ n).filter (fun c => ∀ i, 0 < c i), ∏ i, μ (c i) := by
  classical
  rw [colorLists, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.card_image_of_injective, Fintype.card_piFinset]
    · simp
    · intro col col' h
      funext i
      have := congrArg (fun l => l.map Prod.snd) h
      simp only [List.map_ofFn] at this
      exact congrFun (List.ofFn_injective this) i
  · intro c _ c' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_image] at hl hl'
    obtain ⟨col, -, rfl⟩ := hl
    obtain ⟨col', -, h⟩ := hl'
    apply hne
    funext i
    have := congrArg (fun l => l.map Prod.fst) h
    simp only [List.map_ofFn] at this
    exact (congrFun (List.ofFn_injective this) i).symm

private theorem card_colorLists (μ : ℕ → ℕ) (ℓ n : ℕ) :
    ((colorLists μ ℓ n).card : ℚ) = coeff n (partSeries μ ^ ℓ) := by
  rw [card_colorLists_eq_sum, coeff_power_partSeries]
  push_cast
  rfl

/-! ### Rotations of colored compositions -/

private theorem rotate_mem_colorLists {μ : ℕ → ℕ} {ℓ n : ℕ} {l : List (ℕ × ℕ)}
    (h : l ∈ colorLists μ ℓ n) (j : ℕ) : l.rotate j ∈ colorLists μ ℓ n := by
  rw [mem_colorLists] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], fun x hx => h2 x (List.mem_rotate.mp hx), ?_⟩
  rw [List.map_rotate, (List.rotate_perm _ _).sum_eq, h3]

-- The rotation action of `ℤ/(k+1)ℤ` (as `Fin (k + 1)`) on colored compositions with `k + 1` parts.
@[instance_reducible]
private def rotAction (μ : ℕ → ℕ) (k n : ℕ) :
    AddAction (Fin (k + 1)) {l // l ∈ colorLists μ (k + 1) n} where
  vadd j x := ⟨x.1.rotate j.val, rotate_mem_colorLists x.2 _⟩
  zero_vadd x := Subtype.ext (by
    change x.1.rotate (0 : Fin (k + 1)).val = x.1
    simp)
  add_vadd j j' x := Subtype.ext (by
    change x.1.rotate (j + j').val = (x.1.rotate j'.val).rotate j.val
    have hx : x.1.length = k + 1 := (mem_colorLists.mp x.2).1
    have hmod := List.rotate_mod x.1 (j.val + j'.val)
    rw [hx] at hmod
    rw [List.rotate_rotate, Fin.val_add, hmod, Nat.add_comm j.val])

/-! ### Lists fixed by a rotation -/

private theorem eq_flatten_replicate_of_append_comm {α : Type*} {u : List α} :
    ∀ (k : ℕ) {r : List α}, r.length = k * u.length → u ++ r = r ++ u →
      r = (List.replicate k u).flatten
  | 0, r, hr, _ => by simpa using hr
  | k + 1, r, hr, h => by
    have hle : u.length ≤ r.length := by rw [hr]; exact Nat.le_mul_of_pos_left _ (by omega)
    have htake : r.take u.length = u := by
      have := congrArg (List.take u.length) h
      rwa [List.take_left' rfl, List.take_append_of_le_length hle, eq_comm] at this
    have hr' : r = u ++ r.drop u.length := by
      conv_lhs => rw [← List.take_append_drop u.length r]
      rw [htake]
    have h2 : u ++ r.drop u.length = r.drop u.length ++ u := by
      rw [hr', List.append_assoc] at h
      exact List.append_cancel_left h
    have hlen : (r.drop u.length).length = k * u.length := by
      rw [List.length_drop, hr, Nat.succ_mul]; omega
    rw [hr', eq_flatten_replicate_of_append_comm k hlen h2, List.replicate_succ,
      List.flatten_cons]

private theorem take_flatten_replicate {α : Type*} {u : List α} {k : ℕ} (hk : 0 < k) :
    ((List.replicate k u).flatten).take u.length = u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [zero_add, List.replicate_succ, List.flatten_cons, List.take_left' rfl]

private theorem rotate_flatten_replicate {α : Type*} (u : List α) (k : ℕ) :
    ((List.replicate k u).flatten).rotate u.length = (List.replicate k u).flatten := by
  cases k with
  | zero => simp
  | succ k =>
    rw [List.replicate_succ, List.flatten_cons, List.rotate_append_length_eq,
      ← List.flatten_concat, ← List.replicate_succ']
    simp [List.replicate_succ]

-- A list of length divisible by `g` is fixed by rotation by `g` iff it repeats its first `g` terms.
private theorem rotate_eq_self_iff_flatten {α : Type*} {l : List α} {g : ℕ} (hg : 0 < g)
    (hgl : g ∣ l.length) :
    l.rotate g = l ↔ l = (List.replicate (l.length / g) (l.take g)).flatten := by
  obtain ⟨k, hk⟩ := hgl
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [mul_zero, List.length_eq_zero_iff] at hk
    subst hk
    simp
  have hle : g ≤ l.length := by rw [hk]; exact Nat.le_mul_of_pos_right _ hk0
  have htl : (l.take g).length = g := by rw [List.length_take]; omega
  constructor
  · intro h
    rw [List.rotate_eq_drop_append_take hle] at h
    have hcomm : l.take g ++ l.drop g = l.drop g ++ l.take g := by
      rw [List.take_append_drop, h]
    have hlen : (l.drop g).length = (k - 1) * (l.take g).length := by
      rw [List.length_drop, htl, hk, Nat.sub_one_mul, Nat.mul_comm]
    have := eq_flatten_replicate_of_append_comm (k - 1) hlen hcomm
    rw [hk, Nat.mul_div_cancel_left _ hg]
    conv_lhs => rw [← List.take_append_drop g l, this]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_lt hk0
    simp [List.replicate_succ]
  · intro h
    have key := rotate_flatten_replicate (l.take g) (l.length / g)
    rw [htl, ← h] at key
    exact key

private theorem rotate_mul_eq_self {α : Type*} {l : List α} {g : ℕ} (h : l.rotate g = l)
    (a : ℕ) : l.rotate (g * a) = l := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, h]

-- Rotation by `j` and by `gcd(length, j)` fix the same lists.
private theorem rotate_eq_self_iff_gcd {α : Type*} {l : List α} {j : ℕ} (hj : j < l.length) :
    l.rotate j = l ↔ l.rotate (l.length.gcd j) = l := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [List.rotate_length]
    · have hlt : j.gcd l.length < l.length := lt_of_le_of_lt (Nat.gcd_le_left _ hj0) hj
      obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_gcd hlt
      rw [Nat.gcd_comm, ← ha, List.rotate_mod, rotate_mul_eq_self h]
  · intro h
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_right l.length j
    rw [ha, rotate_mul_eq_self h]

private theorem sum_fst_flatten_replicate (u : List (ℕ × ℕ)) (K : ℕ) :
    (((List.replicate K u).flatten).map Prod.fst).sum = K * (u.map Prod.fst).sum := by
  simp [List.map_flatten, List.sum_flatten, List.map_replicate, List.sum_replicate]

-- A colored composition with `ℓ` parts fixed by rotation by `j` is `ℓ / gcd(ℓ, j)` copies of a
-- colored composition with `gcd(ℓ, j)` parts.
private theorem card_fixed (μ : ℕ → ℕ) {ℓ n j : ℕ} (hj : j < ℓ) :
    ((colorLists μ ℓ n).filter fun l => l.rotate j = l).card =
      if ℓ / ℓ.gcd j ∣ n then (colorLists μ (ℓ.gcd j) (n / (ℓ / ℓ.gcd j))).card else 0 := by
  have hg : 0 < ℓ.gcd j := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgℓ : ℓ.gcd j ∣ ℓ := Nat.gcd_dvd_left _ _
  have hK : 0 < ℓ / ℓ.gcd j := Nat.div_pos (Nat.le_of_dvd (by omega) hgℓ) hg
  have hKg : ℓ / ℓ.gcd j * ℓ.gcd j = ℓ := Nat.div_mul_cancel hgℓ
  have hfix : ∀ l ∈ colorLists μ ℓ n,
      l.rotate j = l ↔ l = (List.replicate (ℓ / ℓ.gcd j) (l.take (ℓ.gcd j))).flatten := by
    intro l hl
    have hlen := (mem_colorLists.mp hl).1
    subst hlen
    rw [rotate_eq_self_iff_gcd hj, rotate_eq_self_iff_flatten hg hgℓ]
  split_ifs with hdvd
  · apply Finset.card_nbij' (fun l => l.take (ℓ.gcd j))
      (fun u => (List.replicate (ℓ / ℓ.gcd j) u).flatten)
    · intro l hl
      simp only [Finset.mem_coe, Finset.mem_filter] at hl
      obtain ⟨hl, hrot⟩ := hl
      obtain ⟨hlen, hval, hs⟩ := mem_colorLists.mp hl
      have he := (hfix l hl).mp hrot
      simp only [Finset.mem_coe]
      rw [mem_colorLists]
      refine ⟨by rw [List.length_take, hlen]; exact Nat.min_eq_left (Nat.le_of_dvd (by omega) hgℓ),
        fun x hx => hval x (List.mem_of_mem_take hx), ?_⟩
      have hsl : (l.map Prod.fst).sum =
          ℓ / ℓ.gcd j * ((l.take (ℓ.gcd j)).map Prod.fst).sum := by
        conv_lhs => rw [he]
        exact sum_fst_flatten_replicate _ _
      rw [hs] at hsl
      rw [hsl, Nat.mul_div_cancel_left _ hK]
    · intro u hu
      simp only [Finset.mem_coe] at hu
      obtain ⟨hlen, hval, hs⟩ := mem_colorLists.mp hu
      simp only [Finset.mem_coe, Finset.mem_filter]
      have hmem : (List.replicate (ℓ / ℓ.gcd j) u).flatten ∈ colorLists μ ℓ n := by
        rw [mem_colorLists]
        refine ⟨by simp [hlen, hKg], ?_, by
          rw [sum_fst_flatten_replicate, hs, Nat.mul_div_cancel' hdvd]⟩
        intro x hx
        simp only [List.mem_flatten, List.mem_replicate] at hx
        obtain ⟨_, ⟨_, rfl⟩, hx⟩ := hx
        exact hval x hx
      refine ⟨hmem, (hfix _ hmem).mpr ?_⟩
      have htk := take_flatten_replicate (u := u) hK
      rw [hlen] at htk
      rw [htk]
    · intro l hl
      simp only [Finset.mem_coe, Finset.mem_filter] at hl
      exact ((hfix l hl.1).mp hl.2).symm
    · intro u hu
      simp only [Finset.mem_coe] at hu
      have hlen := (mem_colorLists.mp hu).1
      change ((List.replicate (ℓ / ℓ.gcd j) u).flatten).take (ℓ.gcd j) = u
      have htk := take_flatten_replicate (u := u) hK
      rwa [hlen] at htk
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l hl hrot
    apply hdvd
    have he := (hfix l hl).mp hrot
    obtain ⟨-, -, hs⟩ := mem_colorLists.mp hl
    refine ⟨((l.take (ℓ.gcd j)).map Prod.fst).sum, ?_⟩
    rw [← hs]
    conv_lhs => rw [he]
    exact sum_fst_flatten_replicate _ _

/-! ### Burnside's lemma for the rotation action -/

private abbrev ColorSub (μ : ℕ → ℕ) (ℓ n : ℕ) := {l // l ∈ colorLists μ ℓ n}

private theorem card_cycles_mul (μ : ℕ → ℕ) (k n : ℕ) :
    (k + 1) * ((colorLists μ (k + 1) n).image (fun l : List (ℕ × ℕ) => (l : Cycle (ℕ × ℕ)))).card =
      ∑ j ∈ Finset.range (k + 1),
        ((colorLists μ (k + 1) n).filter fun l => l.rotate j = l).card := by
  classical
  let _ := rotAction μ k n
  have hB := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (Fin (k + 1))
    (ColorSub μ (k + 1) n)
  rw [Fintype.card_fin] at hB
  simp only [Fintype.card_eq_nat_card] at hB
  have hfixcard (j : Fin (k + 1)) : Nat.card (AddAction.fixedBy (ColorSub μ (k + 1) n) j) =
      ((colorLists μ (k + 1) n).filter fun l => l.rotate j.val = l).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, congrArg Subtype.val x.2⟩⟩
        invFun := fun y => ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩,
          Subtype.ext (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hlen (x : ColorSub μ (k + 1) n) : x.1.length = k + 1 := (mem_colorLists.mp x.2).1
  let f : Quotient (AddAction.orbitRel (Fin (k + 1)) (ColorSub μ (k + 1) n)) →
      {c // c ∈ (colorLists μ (k + 1) n).image (fun l : List (ℕ × ℕ) => (l : Cycle (ℕ × ℕ)))} :=
    Quotient.lift (fun x => ⟨(x.1 : Cycle (ℕ × ℕ)), Finset.mem_image_of_mem _ x.2⟩)
      (by
        intro a b hab
        obtain ⟨g, hg⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp hab)
        refine Subtype.ext (Cycle.coe_eq_coe.mpr (List.IsRotated.symm ⟨g.val, ?_⟩))
        exact congrArg Subtype.val hg)
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      induction a using Quotient.inductionOn with | h a => ?_
      induction b using Quotient.inductionOn with | h b => ?_
      obtain ⟨r, hr⟩ := Cycle.coe_eq_coe.mp (congrArg Subtype.val h)
      refine Quotient.sound (s := AddAction.orbitRel (Fin (k + 1)) (ColorSub μ (k + 1) n))
        ((AddAction.orbitRel (Fin (k + 1)) (ColorSub μ (k + 1) n)).iseqv.symm
          (AddAction.orbitRel_apply.mpr
          (AddAction.mem_orbit_iff.mpr ⟨Fin.ofNat (k + 1) r, Subtype.ext ?_⟩)))
      change a.1.rotate (Fin.ofNat (k + 1) r).val = b.1
      have hmod := List.rotate_mod a.1 r
      rw [hlen a] at hmod
      rw [Fin.val_ofNat, hmod, hr]
    · rintro ⟨c, hc⟩
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨Quotient.mk _ ⟨l, hl⟩, rfl⟩
  have hquot : Nat.card (Quotient (AddAction.orbitRel (Fin (k + 1)) (ColorSub μ (k + 1) n))) =
      ((colorLists μ (k + 1) n).image (fun l : List (ℕ × ℕ) => (l : Cycle (ℕ × ℕ)))).card := by
    rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_finsetCard]
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => ((colorLists μ (k + 1) n).filter fun l => l.rotate j = l).card), mul_comm,
    ← hquot, ← hB]
  exact Finset.sum_congr rfl fun j _ => hfixcard j

-- The number of cyclic colored compositions of `n` with `ℓ = k + 1` parts.
private theorem card_cycles_eq (μ : ℕ → ℕ) (k n : ℕ) :
    (((colorLists μ (k + 1) n).image
        (fun l : List (ℕ × ℕ) => (l : Cycle (ℕ × ℕ)))).card : ℚ) =
      ∑ d ∈ (k + 1).divisors, if d ∣ n then
        (Nat.totient d : ℚ) / (k + 1 : ℕ) * coeff (n / d) (partSeries μ ^ ((k + 1) / d))
      else 0 := by
  have hℓ : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have key : ((k + 1 : ℕ) : ℚ) * (((colorLists μ (k + 1) n).image
        (fun l : List (ℕ × ℕ) => (l : Cycle (ℕ × ℕ)))).card : ℚ) =
      ∑ d ∈ (k + 1).divisors, if d ∣ n then
        (Nat.totient d : ℚ) * coeff (n / d) (partSeries μ ^ ((k + 1) / d)) else 0 := by
    rw [← Nat.cast_mul, card_cycles_mul, Nat.cast_sum,
      Finset.sum_congr rfl fun j hj => by rw [card_fixed μ (Finset.mem_range.mp hj)],
      ← Finset.sum_fiberwise_of_maps_to (g := (k + 1).gcd) (t := (k + 1).divisors)
        (fun j _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by omega⟩)]
    conv_rhs => rw [← Nat.sum_div_divisors]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hgℓ := Nat.dvd_of_mem_divisors hg
    rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const,
      ← Nat.totient_div_of_dvd hgℓ, Nat.div_div_self hgℓ (by omega), nsmul_eq_mul]
    split_ifs <;> simp [card_colorLists]
  rw [← mul_right_inj' hℓ, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs
  · field_simp
  · simp

private theorem cyclicCompositionCountMod_eq_sum_card (μ : ℕ → ℕ) (m q n : ℕ) :
    cyclicCompositionCountMod μ m q n =
      ∑ k ∈ (Finset.range n).filter (fun k => (k + 1) % m = q % m),
        ((colorLists μ (k + 1) n).image (fun l : List (ℕ × ℕ) => (l : Cycle (ℕ × ℕ)))).card := by
  have hinner : ∀ k, (((Finset.Nat.antidiagonalTuple (k + 1) n).filter
      fun c => ∀ i, 0 < c i).biUnion fun c =>
        (Fintype.piFinset fun i => Finset.range (μ (c i))).image fun col =>
          ((List.ofFn fun i => (c i, col i) : List (ℕ × ℕ)) : Cycle (ℕ × ℕ))) =
      (colorLists μ (k + 1) n).image (fun l : List (ℕ × ℕ) => (l : Cycle (ℕ × ℕ))) := by
    intro k
    rw [colorLists, Finset.biUnion_image]
    simp only [Finset.image_image, Function.comp_def]
  rw [cyclicCompositionCountMod]
  simp only [hinner]
  rw [Finset.card_biUnion]
  intro k _ k' _ hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro c hc hc'
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨l', hl', h⟩ := Finset.mem_image.mp hc'
  apply hne
  have := congrArg Cycle.length h
  simp only [Cycle.length_coe] at this
  rw [(mem_colorLists.mp hl).1, (mem_colorLists.mp hl').1] at this
  omega

/-! ### Coefficients of the substituted logarithmic series -/

/-- Coefficients of `logSeriesMod` after substituting `partSeries`: for every `μ`, `m`, `s` and
`N`, the coefficient of `x^N` in `L_{m,s}(j^μ(x))` is the sum, over `r ≤ N` with `r ≠ 0` and
`r ≡ s (mod m)`, of `r⁻¹` times the coefficient of `x^N` in `j^μ(x)^r`.

Derived here as a step toward `cyclicCompositionCountMod_eq_sum_logSeriesMod`. -/
public theorem coeff_logSeriesMod_subst (μ : ℕ → ℕ) (m s N : ℕ) :
    coeff N ((logSeriesMod m s).subst (partSeries μ)) =
      ∑ r ∈ Finset.range (N + 1),
        if r ≠ 0 ∧ r % m = s % m then (r : ℚ)⁻¹ * coeff N (partSeries μ ^ r) else 0 := by
  have h0 : constantCoeff (partSeries μ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_partSeries]
    simp
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  have hsub : Function.support (fun r => coeff r (logSeriesMod m s) •
      coeff N (partSeries μ ^ r)) ⊆ (Finset.range (N + 1) : Set ℕ) := by
    intro r hr
    by_contra h
    have hNr : N < r := by simpa using h
    apply Function.mem_support.mp hr
    rw [coeff_of_lt_order N ((show (N : ℕ∞) < r by exact_mod_cast hNr).trans_le
      (le_order_pow_of_constantCoeff_eq_zero r h0)), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_logSeriesMod, smul_eq_mul]
  split_ifs <;> simp

/-! ### Bowman's formula -/

-- For each divisor `k` of `n`, the sum over residues `s` collapses to `s = r % m`.
private theorem sum_residues_eq (μ : ℕ → ℕ) {m q : ℕ} (hm : 0 < m) (k N : ℕ) :
    ∑ s ∈ (Finset.range m).filter (fun s => k * s % m = q),
        (Nat.totient k : ℚ) / k * coeff N ((logSeriesMod m s).subst (partSeries μ)) =
      ∑ r ∈ Finset.range (N + 1), if r ≠ 0 ∧ k * r % m = q then
        (Nat.totient k : ℚ) / k * ((r : ℚ)⁻¹ * coeff N (partSeries μ ^ r)) else 0 := by
  simp_rw [coeff_logSeriesMod_subst, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_filter, Finset.sum_eq_single (r % m)]
  · have hmod : k * (r % m) % m = k * r % m := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    simp only [Nat.mod_mod, hmod]
    by_cases h1 : r ≠ 0 <;> by_cases h2 : k * r % m = q <;> simp [h1, h2]
  · intro s hs hne
    have hsm : s % m = s := Nat.mod_eq_of_lt (Finset.mem_range.mp hs)
    split_ifs with h1 h2
    · exact absurd (h2.2.trans hsm).symm hne
    · simp
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ hm)) h

/-- The cyclic count for an arbitrary multiplicity `μ`: for `q < m` and every `n`,
`d(ℕ_[μ], m, q; n)` equals the sum over divisors `k` of `n` and residues `0 ≤ s < m` with
`k s ≡ q (mod m)` of `(φ(k)/k)` times the coefficient of `x^{n/k}` in `L_{m,s}(j^μ(x))`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 3, p. 9, and Section 5, first paragraph, p. 26 (`jis-2024-24.3.6-thm-3`). -/
public theorem cyclicCompositionCountMod_eq_sum_logSeriesMod_mult (μ : ℕ → ℕ) {m q : ℕ}
    (hq : q < m) (n : ℕ) :
    (cyclicCompositionCountMod μ m q n : ℚ)
      = ∑ k ∈ n.divisors, ∑ s ∈ (Finset.range m).filter (fun s => k * s % m = q),
          ((Nat.totient k : ℚ) / k) * coeff (n / k) ((logSeriesMod m s).subst (partSeries μ)) := by
  have hm : 0 < m := by omega
  have hqm : q % m = q := Nat.mod_eq_of_lt hq
  rw [cyclicCompositionCountMod_eq_sum_card, Nat.cast_sum]
  simp_rw [card_cycles_eq]
  rw [Finset.sum_congr rfl fun k _ => sum_residues_eq μ hm k (n / k), Finset.sum_sigma',
    Finset.sum_sigma']
  -- The terms correspond under `(ℓ - 1, k) ↦ (k, ℓ / k)`, where `ℓ` is the number of parts.
  have hval : ∀ i d : ℕ, d ∣ i + 1 → d ∣ n → (i + 1) % m = q →
      (if d ∣ n then (Nat.totient d : ℚ) / (i + 1 : ℕ) *
          coeff (n / d) (partSeries μ ^ ((i + 1) / d)) else 0) =
        if (i + 1) / d ≠ 0 ∧ d * ((i + 1) / d) % m = q then
          (Nat.totient d : ℚ) / d * ((((i + 1) / d : ℕ) : ℚ)⁻¹ *
            coeff (n / d) (partSeries μ ^ ((i + 1) / d))) else 0 := by
    intro i d hdi hdn hiq
    have hd : 0 < d := Nat.pos_of_dvd_of_pos hdi (by omega)
    have hmul : d * ((i + 1) / d) = i + 1 := Nat.mul_div_cancel' hdi
    have hr : (i + 1) / d ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    rw [ite_eq_left hdn, ite_eq_left ⟨hr, by rw [hmul, hiq]⟩]
    have hcast : ((i + 1 : ℕ) : ℚ) = (d : ℚ) * (((i + 1) / d : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, hmul]
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hr' : (((i + 1) / d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hr
    rw [hcast]
    field_simp
  apply Finset.sum_bij_ne_zero (fun x _ _ => (⟨x.2, (x.1 + 1) / x.2⟩ : Σ _ : ℕ, ℕ))
  · intro x hx hne
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨⟨hxn, -⟩, hxd⟩ := hx
    have hdn : x.2 ∣ n := by
      by_contra h
      exact hne (ite_eq_right h)
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_range]
    refine ⟨⟨hdn, by omega⟩, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
  · intro x hx _ y hy _ h
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hx hy
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hx' := Nat.mul_div_cancel' hx.2.1
    have hy' := Nat.mul_div_cancel' hy.2.1
    rw [h2, h1] at hx'
    have : x.1 = y.1 := by
      have := hx'.symm.trans hy'
      omega
    exact Sigma.ext this (heq_of_eq h1)
  · intro y hy hne
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_range] at hy
    obtain ⟨⟨hdn, hn0⟩, hyr⟩ := hy
    have hcond : y.2 ≠ 0 ∧ y.1 * y.2 % m = q := by
      by_contra h
      exact hne (ite_eq_right h)
    have hd : 0 < y.1 := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hle : y.1 * y.2 ≤ n := by
      calc y.1 * y.2 ≤ y.1 * (n / y.1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ n := Nat.mul_div_le n y.1
    have hpos : 0 < y.1 * y.2 := Nat.mul_pos hd (Nat.pos_of_ne_zero hcond.1)
    have hsucc : y.1 * y.2 - 1 + 1 = y.1 * y.2 := by omega
    have hdiv : (y.1 * y.2 - 1 + 1) / y.1 = y.2 := by
      rw [hsucc, Nat.mul_div_cancel_left _ hd]
    have hmem : (⟨y.1 * y.2 - 1, y.1⟩ : Σ _ : ℕ, ℕ) ∈
        ((Finset.range n).filter (fun k => (k + 1) % m = q % m)).sigma
          (fun k => (k + 1).divisors) := by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      refine ⟨⟨by omega, by rw [hsucc, hqm, hcond.2]⟩, ⟨by rw [hsucc]; exact dvd_mul_right _ _,
        by omega⟩⟩
    refine ⟨⟨y.1 * y.2 - 1, y.1⟩, hmem, ?_, ?_⟩
    · rw [hval _ _ (by rw [hsucc]; exact dvd_mul_right _ _) hdn
        (by rw [hsucc, hcond.2]), hdiv]
      exact hne
    · simp only [hdiv]
  · intro x hx hne
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hx
    have hdn : x.2 ∣ n := by
      by_contra h
      exact hne (ite_eq_right h)
    exact hval x.1 x.2 hx.2.1 hdn (by rw [hx.1.2, hqm])

/-- Theorem 3 (cyclic compositions), coefficient of `xⁿ` in
`h^A_{m,q}(x) = ∑_{k ≥ 1} ∑_{0 ≤ s < m, ks ≡ q (mod m)} (φ(k)/k) L_{m,s}(j^A(x^k))`:
since `L_{m,s}(j^A(x^k))` is `L_{m,s}(j^A(x))` with `x` replaced by `x^k`, its `xⁿ`
coefficient is the `x^{n/k}` coefficient of `L_{m,s}(j^A(x))` when `k ∣ n` and `0` otherwise.
Holds for every `n` (both sides vanish at `n = 0`).

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 3 (`jis-2024-24.3.6-thm-3`). -/
public theorem cyclicCompositionCountMod_eq_sum_logSeriesMod (A : Set ℕ)
    [DecidablePred (· ∈ A)] {m q : ℕ} (hq : q < m) (n : ℕ) :
    (cyclicCompositionCountMod (setMultiplicity A) m q n : ℚ)
      = ∑ k ∈ n.divisors, ∑ s ∈ (Finset.range m).filter (fun s => k * s % m = q),
          ((Nat.totient k : ℚ) / k)
            * PowerSeries.coeff (n / k)
                ((logSeriesMod m s).subst (partSeries (setMultiplicity A))) :=
  cyclicCompositionCountMod_eq_sum_logSeriesMod_mult (setMultiplicity A) hq n

end MetaMathlibExt
