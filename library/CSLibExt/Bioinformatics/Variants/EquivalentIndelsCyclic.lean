/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Variants.EquivalentIndels
public import Mathlib.Data.List.PeriodicityLemma
import MathlibExt.Data.List.EquivalentDeletions

/-!
# Computing the region of equivalence of a DNA indel

`scanUPS` computes the Universal Positioning System coordinate of an insertion or deletion on a
DNA reference (`Fin 4` encodes A, C, G, T as 0, 1, 2, 3). Positions count bases *before* the
edit: zero is the first possible cut. We use `IndelCall.IsValid`, `IndelCall.alt` and
`IndelCall.Equivalent` for validity, alternate sequence and same-type, same-length equivalence.

Viewed as a deletion from the longer of the two sequences, an edit of length `n` can cross
boundary `k` to `k + 1` precisely when bases `k` and `k + n` agree. The two walks from the
reported position stop at the ends of the equivalence interval. The allele at the left end is
read from the longer sequence, not necessarily from the reference (consider an insertion).

Hasan, Wu, Watson and Zhang, *UPS-indel: a Universal Positioning System for Indels* (2017),
Theorem 1 and Table 2, give the rotation result and the outward extension procedure. The
implementation uses the neighboring-deletions criterion of Assmus, Kleffe, Schmitt and Brockmann,
*Equivalent indels — ambiguous functional classes and redundancy in databases* (2013), Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.Variants.EquivalentIndelsCyclic

open IndelCall (longer)

private abbrev DNA := List (Fin 4)

private def cut (w : DNA) (n q : ℕ) : DNA := w.take q ++ w.drop (q + n)

private def edge (w : DNA) (n k : ℕ) : Bool := decide (w[k]? = w[k + n]?)

private theorem edge_iff {w : DNA} {n k : ℕ} (h : k + 1 + n ≤ w.length) :
    edge w n k = true ↔ cut w n k = cut w n (k + 1) := by
  rw [edge, decide_eq_true_eq, List.getElem?_eq_getElem (show k < w.length by omega),
    List.getElem?_eq_getElem (show k + n < w.length by omega), Option.some_inj]
  exact ((List.contiguity_of_equivalent_deletions w n).1 k h).symm

-- Starting at distance `i`, cross at most `fuel` consecutive matching edges.
private def walk (ok : ℕ → Bool) (i fuel : ℕ) : ℕ :=
  i + ((List.range' i fuel).takeWhile ok).length

private theorem walk_stop (ok : ℕ → Bool) (i fuel last : ℕ) (hi : i ≤ last)
    (hf : last ≤ i + fuel) (hon : ∀ j, i ≤ j → j < last → ok j = true)
    (hoff : last < i + fuel → ok last = false) : walk ok i fuel = last := by
  induction fuel generalizing i with
  | zero => simpa [walk] using (show i = last by omega)
  | succ f ih =>
    by_cases h : i = last
    · subst i
      simp [walk, List.range'_succ, hoff (by omega)]
    · have hnext := ih (i + 1) (by omega) (by omega) (fun j hj => hon j (by omega))
        (fun hj => hoff (by omega))
      simpa [walk, List.range'_succ, hon i le_rfl (by omega), Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hnext

private def bounds (w : DNA) (n p : ℕ) : ℕ × ℕ :=
  (p - ((List.range' 0 p).takeWhile fun i => edge w n (p - (i + 1))).length,
   p + ((List.range' 0 (w.length - n - p)).takeWhile fun i => edge w n (p + i)).length)

private theorem bounds_eq {R : DNA} {x : IndelCall (Fin 4)} (hx : x.IsValid R)
    {a b : ℕ} (hap : a ≤ x.pos) (hpb : x.pos ≤ b) (reg : regionOfEquivalence R x = Set.Icc a b) :
    bounds (longer R x) x.str.length x.pos = (a, b) := by
  let W := longer R x
  let n := x.str.length
  let p := x.pos
  have mem (q : ℕ) : a ≤ q ∧ q ≤ b ↔ q + n ≤ W.length ∧ cut W n q = cut W n p := by
    rw [← Set.mem_Icc, ← reg]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨-, hq, hc, -⟩ := (IndelCall.equivalent_iff hx y).mp hy
      exact ⟨hq, hc⟩
    · rintro ⟨hq, hc⟩
      exact ⟨⟨x.type, q, (W.drop q).take n⟩,
        (IndelCall.equivalent_iff hx _).mpr ⟨rfl, hq, hc, rfl⟩, rfl⟩
  have hab := hap.trans hpb
  obtain ⟨hb, cb⟩ := (mem b).mp ⟨hab, le_rfl⟩
  have inside (k : ℕ) (ha : a ≤ k) (hk : k < b) : edge W n k = true :=
    (edge_iff (by omega)).mpr (((mem k).mp ⟨ha, hk.le⟩).2.trans
      ((mem (k + 1)).mp ⟨by omega, by omega⟩).2.symm)
  have left (ha : 0 < a) : edge W n (a - 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have he := (edge_iff (by omega)).mp h
    rw [show a - 1 + 1 = a by omega] at he
    have hc := he.trans ((mem a).mp ⟨le_rfl, hab⟩).2
    have := ((mem (a - 1)).mpr ⟨by omega, hc⟩).1
    omega
  have right (hr : b + n < W.length) : edge W n b = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have he := (edge_iff (by omega)).mp h
    have := ((mem (b + 1)).mpr ⟨by omega, he.symm.trans cb⟩).2
    omega
  change a ≤ p at hap
  change p ≤ b at hpb
  have hl := walk_stop (fun i => edge W n (p - (i + 1))) 0 p (p - a) (by omega) (by omega)
    (fun j _ hj => inside _ (by omega) (by omega)) (fun hj => by
      rw [show p - (p - a + 1) = a - 1 by omega]
      exact left (by omega))
  have hr := walk_stop (fun i => edge W n (p + i)) 0 (W.length - n - p) (b - p)
    (by omega) (by omega) (fun j _ hj => inside _ (by omega) (by omega)) (fun hj => by
      rw [show p + (b - p) = b by omega]
      exact right (by omega))
  simp only [walk, Nat.zero_add] at hl hr
  change (p - _, p + _) = (a, b)
  rw [hl, hr, show p - (p - a) = a by omega, show p + (b - p) = b by omega]

/-- For a DNA reference `R` and call `x`, return `none` if `x` is invalid. Otherwise return
`some (type, left allele, left cut, right cut)`. Starting at the reported cut, extend left and
right while the neighboring bases one allele length apart agree in the longer sequence (alternate
for an insertion, reference for a deletion), without crossing either end. Read the left allele
from that sequence at the left cut. Cuts count reference bases preceding the edit.

Source: Hasan et al., *UPS-indel* (2017), Table 2, extends outward to find both bounds but prints
its input `pattern` in steps 27 and 29. The paper's UVCF example interprets the allele at the left
end of the interval; we return the allele rotated to that cut. The bounded base comparisons and
invalid-input convention are implementation choices here. -/
def scanUPS (R : List (Fin 4)) (x : IndelCall (Fin 4)) :
    Option (IndelType × List (Fin 4) × ℕ × ℕ) :=
  if x.IsValid R then
    let w := match x.type with | .insertion => x.alt R | .deletion => R
    let n := x.str.length
    let count (limit : ℕ) (cutAt : ℕ → ℕ) := ((List.range' 0 limit).takeWhile fun i =>
      let k := cutAt i
      decide (w[k]? = w[k + n]?)).length
    let a := x.pos - count x.pos (fun i => x.pos - (i + 1))
    let b := x.pos + count (w.length - n - x.pos) (fun i => x.pos + i)
    some (x.type, (w.drop a).take n, a, b)
  else none

/-- On any DNA reference and insertion or deletion call, `scanUPS` returns the set-defined UPS
coordinate for a valid call and `none` for an invalid one. Validity requires a nonempty allele,
an in-bounds cut, and, for a deletion, that the entire allele match the reference there.

Derived here for the two walks from the region of equivalence and UPS coordinate of Hasan et al.,
*UPS-indel* (2017), Theorem 1 and Table 2. -/
theorem scanUPS_eq (R : List (Fin 4)) (x : IndelCall (Fin 4)) :
    scanUPS R x = if x.IsValid R then some (upsCoordinate R x) else none := by
  by_cases hx : x.IsValid R
  · obtain ⟨a, b, _, _, hap, hpb, reg, _⟩ := equivalent_indels_are_cyclic_permutations R x hx
    have hab := hap.trans hpb
    rw [scanUPS, ite_eq_left hx, ite_eq_left hx]
    let w := longer R x
    let ends := bounds w x.str.length x.pos
    change some (x.type, (w.drop ends.1).take x.str.length, ends.1, ends.2) = _
    have hends : ends = (a, b) := bounds_eq hx hap hpb reg
    rw [hends]
    cases ht : x.type <;> simp [upsCoordinate, reg, csInf_Icc hab, csSup_Icc hab, w, longer, ht]
  · simp [scanUPS, hx]

/-- Two valid calls on the same DNA reference are equivalent exactly when their computed UPS
coordinates agree (type, allele at the left cut, and both endpoints).

Source: Hasan et al., *UPS-indel* (2017), Materials and Methods, UPS-coordinate comparison;
the equivalence for `scanUPS` is derived here. -/
theorem equivalent_iff_scanUPS_eq {R : List (Fin 4)} {x y : IndelCall (Fin 4)}
    (hx : x.IsValid R) (hy : y.IsValid R) : x.Equivalent R y ↔ scanUPS R x = scanUPS R y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := equivalent_indels_are_cyclic_permutations R x hx
  simpa only [scanUPS_eq, ite_eq_left hx, ite_eq_left hy, Option.some.injEq] using h y hy

private theorem period_of_exchange {d s e : DNA} (h : d ++ s = s ++ e) : s.HasPeriod d.length := by
  change s <+: s.take d.length ++ s
  by_cases hd : d.length ≤ s.length
  · have ht : d = s.take d.length := by
      simpa [List.take_append, Nat.sub_eq_zero_of_le hd] using congrArg (List.take d.length) h
    rw [← ht]
    exact ⟨e, h.symm⟩
  · rw [List.take_of_length_le (by omega)]
    exact ⟨s, rfl⟩

/-- If scanning a call `x` on a DNA reference `R` returns `(t, d, a, b)`, its cut is in `[a,b]`
(up to and including both ends), and that interval is exactly its region of equivalence. A call
`y` is equivalent to `x` exactly when it has type `t`, its cut `q` is in `[a,b]`, and its allele
is `d` rotated left by `q - a` bases. For any equivalent placements `y,z` of `x` at cuts `i ≤ j`,
the reference stretch `s` of length `j - i` starting at `i` has period `|y.str|` and satisfies
`y.str ++ s = s ++ z.str`. For some words `u,v` and natural `k`, the two alleles are `uv` and
`vu`, respectively, and `s` consists of `k` copies of `uv` followed by `u`.

Sources: Hasan et al., *UPS-indel* (2017), Theorem 1 and Table 2, for cyclic shifts across the
region; Lyndon and Schützenberger (1962), §2, Lemma 2, for the word decomposition. The statement
about computed endpoints and the explicit period predicate are derived here. -/
theorem placements_of_scanUPS {R : List (Fin 4)} {x : IndelCall (Fin 4)} {t : IndelType}
    {d : List (Fin 4)} {a b : ℕ} (hout : scanUPS R x = some (t, d, a, b)) :
    a ≤ x.pos ∧ x.pos ≤ b ∧ regionOfEquivalence R x = Set.Icc a b ∧
      (∀ y : IndelCall (Fin 4), x.Equivalent R y ↔
        y.type = t ∧ a ≤ y.pos ∧ y.pos ≤ b ∧ y.str = d.rotate (y.pos - a)) ∧
      ∀ y z : IndelCall (Fin 4), x.Equivalent R y → x.Equivalent R z → y.pos ≤ z.pos →
        let s := (R.drop y.pos).take (z.pos - y.pos)
        s.HasPeriod y.str.length ∧ y.str ++ s = s ++ z.str ∧
          ∃ (u v : List (Fin 4)) (k : ℕ), y.str = u ++ v ∧ z.str = v ++ u ∧
            s = (List.replicate k (u ++ v)).flatten ++ u := by
  rw [scanUPS_eq] at hout
  split at hout
  · rename_i hx
    obtain ⟨l, r, w, hc, hl, hr, reg, cls, _, exch, _⟩ :=
      equivalent_indels_are_cyclic_permutations R x hx
    rw [hc] at hout
    simp only [Option.some.injEq, Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hout
    refine ⟨hl, hr, reg, cls, fun y z hy hz hpos => ?_⟩
    obtain ⟨he, hconj⟩ := exch y z hy hz hpos
    exact ⟨period_of_exchange he, he, hconj⟩
  · contradiction

end Cslib.Bioinformatics.Variants.EquivalentIndelsCyclic
