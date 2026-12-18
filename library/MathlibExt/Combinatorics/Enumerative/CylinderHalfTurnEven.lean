/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings

/-!
# Half-turns of cylinders of even height

A horizontal shift followed by a half-turn interchanges the even and odd rows. Each cell
therefore lies in a pair, and a tiling fixed by this symmetry is determined by its tiles in
the even rows. The tile action need only be an involution: it need not be supplied as part
of the paper's action of a group of rectangle symmetries.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorems 20 and 29, equation (22a).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
-/

namespace MetaMathlibExt

private theorem fixedTilingCount_shiftedHalfTurn {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (a : ZMod n) (σ : Equiv.Perm T)
    (hσ : Function.Involutive σ) (hm : Even m) :
    fixedTilingCount (fun c => cellR2 n m (c.1 + a, c.2)) σ = Fintype.card T ^ (n * m / 2) := by
  let φ (c : ZMod n × ZMod m) := cellR2 n m (c.1 + a, c.2)
  have hφ : Function.Involutive φ := fun c => Prod.ext
    (by simp [φ, cellR2, sub_eq_add_neg, add_assoc, add_comm])
    (by simp [φ, cellR2])
  let parity := ZMod.castHom (even_iff_two_dvd.mp hm) (ZMod 2)
  let p (c : ZMod n × ZMod m) := parity c.2 = 0
  have flip (c) : p (φ c) ↔ ¬p c := by
    change parity (-1 - c.2) = 0 ↔ parity c.2 ≠ 0
    rw [map_sub, map_neg, map_one]
    exact (by decide : ∀ y : ZMod 2, -1 - y = 0 ↔ y ≠ 0) _
  have free (c) : φ c ≠ c := fun h => iff_not_self (h ▸ flip c)
  let _ : IsEmpty {c // φ c = c} := ⟨fun c => free c.1 c.2⟩
  -- The half-turn bijects the complement of the representatives with the representatives.
  let e : {c // ¬p c} ≃ Subtype p := (hφ.toPerm φ).subtypeEquiv fun c => (flip c).symm
  have hcard : n * m - Fintype.card (Subtype p) = Fintype.card (Subtype p) := by
    simpa only [Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card] using Fintype.card_congr e
  have hreps : Fintype.card (Subtype p) = n * m / 2 := by omega
  rw [fixedTilingCount, Fintype.card_congr (fixedTilingsEquiv φ hφ p
    (fun c h => (free c h).elim) (fun c _ => flip c) σ hσ)]
  simp [hreps]

/-- **Cylinder fixed-tiling count for the half-turn when $m$ is even.** Let $n, m$ be positive
integers with $m$ even, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation
of $T$ with $\sigma^2=1$. For each horizontal shift $a \in \mathbb{Z}/n\mathbb{Z}$, count the maps
$F : \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z} \to T$ satisfying
$F(-1-x-a,-1-y)=\sigma(F(x,y))$ at every cell. The sum of these counts over all shifts is
$n \cdot |T|^{nm/2}$.

Source: Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 29, equation (22a). -/
public theorem cylinder_r2_m_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hm : Even m) :
    cylinderShiftSum n m (cellR2 n m) σ = n * Fintype.card T ^ (n * m / 2) := by
  have htiles : Function.Involutive σ := fun t => by simpa [sq] using DFunLike.congr_fun hσ t
  rw [cylinderShiftSum, Finset.sum_const_nat (fun a _ => fixedTilingCount_shiftedHalfTurn n m a σ
    htiles hm), Finset.card_univ, ZMod.card]

end MetaMathlibExt
