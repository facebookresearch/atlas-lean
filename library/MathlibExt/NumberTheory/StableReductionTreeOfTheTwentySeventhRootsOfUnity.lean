/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# The disk tree of the twenty-seventh roots of unity
-/
namespace CyclotomicDiskTree
open Finset
private def depth (d : ℕ) : ℕ :=
  if 9 ∣ d then 9 else if 3 ∣ d then 3 else 1

private lemma arithmetic {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (z : R)
    (hz : IsPrimitiveRoot z 27) (red : R →+* ZMod 3) (res : red z = 1) (v : R → ℕ)
    (unit : ∀ x, red x ≠ 0 → v x = 0)
    (mul : ∀ x y : R, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y)
    (add : ∀ x y : R, x ≠ 0 → y ≠ 0 → v x < v y → v (x + y) = v x) (vp : v 3 = 18)
    (pi : v (z - 1) = 1) :
    ∀ a b : Fin 27, a < b → v (z ^ b.val - z ^ a.val) = depth (b.val - a.val) := by
  have nz : z ≠ 0 := hz.ne_zero (by decide)
  have nonz (d : ℕ) (h : 0 < d) (h' : d < 27) : z ^ d - 1 ≠ 0 := by
    intro e
    have u := hz.dvd_of_pow_eq_one d (sub_eq_zero.mp e); omega
  have zn (i : ℕ) : v (z ^ i) = 0 := unit _ (by simp [res])
  have powv (x : R) (hn : x ≠ 0) : ∀ n : ℕ, v (x ^ n) = n * v x := by
    intro n
    induction n with
    | zero => simpa using unit 1 (by simp)
    | succ n ih => rw [pow_succ, mul _ _ (pow_ne_zero n hn) hn, ih, Nat.succ_mul]
  have cube (d : ℕ) (h : 0 < d) (lt : d < 27) (vd : v (z ^ d - 1) < 9) :
    v (z ^ (3 * d) - 1) = 3 * v (z ^ d - 1) := by
    let x := z ^ d - 1; have h0 : x ≠ 0 := nonz d h lt
    have e : z ^ (3 * d) - 1 = x ^ 3 + (3 * x) * z ^ d := by
      dsimp [x]
      rw [Nat.mul_comm, pow_mul]; ring
    rw [e,
      add _ _ (pow_ne_zero _ h0)
        (mul_ne_zero (mul_ne_zero (by norm_num) h0) (pow_ne_zero _ nz)),
      powv _ h0]
    rw [powv _ h0, mul _ _ (mul_ne_zero (by norm_num) h0) (pow_ne_zero _ nz),
      mul _ _ (by norm_num) h0, vp, zn]
    dsimp [x]; omega
  have third : v (z ^ 3 - 1) = 3 := by
    simpa [pi] using cube 1 (by decide) (by decide) (by simp [pi])
  have ninth : v (z ^ 9 - 1) = 9 := by
    simpa [third] using cube 3 (by decide) (by decide) (by rw [third]; decide)
  intro a b hab; let d := b.val - a.val; let t := depth d; let j := d / t
  have hd : 0 < d ∧ d < 27 := by
    dsimp [d]; have u := a.isLt; have w := b.isLt
    change a.val < b.val at hab; omega
  have split : t * j = d ∧ ¬3 ∣ j ∧ 0 < t ∧ t < 27 := by
    have c :
      (∀ d : Fin 27,
        d.val ≠ 0 →
          depth d.val * (d.val / depth d.val) = d.val ∧
            ¬3 ∣ d.val / depth d.val ∧ 0 < depth d.val ∧ depth d.val < 27) :=
      by decide +kernel
    exact c ⟨d, hd.2⟩ hd.1.ne'
  have geom : red (∑ i ∈ range j, (z ^ t) ^ i) = (j : ZMod 3) := by simp [res]
  have ge : red (∑ i ∈ range j, (z ^ t) ^ i) ≠ 0 := by
    rw [geom]; intro h
    exact split.2.1 ((ZMod.natCast_eq_zero_iff ..).mp h)
  have gn : (∑ i ∈ range j, (z ^ t) ^ i) ≠ 0 := fun u => ge (by rw [u, map_zero])
  have valT : v (z ^ t - 1) = t := by
    dsimp [t, depth]
    split_ifs <;> simp [ninth, third, pi]
  have eq :
    z ^ b.val - z ^ a.val = z ^ a.val * ((∑ i ∈ range j, (z ^ t) ^ i) * (z ^ t - 1)) := by
    rw [geom_sum_mul, ← pow_mul, split.1, mul_sub, ← pow_add, mul_one,
      show a.val + d = b.val by dsimp [d]; change a.val < b.val at hab; omega]
  rw [eq, mul _ _ (pow_ne_zero _ nz) (mul_ne_zero gn (nonz t split.2.2.1 split.2.2.2)),
    mul _ _ gn (nonz t split.2.2.1 split.2.2.2), zn, unit _ ge, valT]
  simp [t, d]

private def sizes : Fin 3 → ℕ :=
  ![1, 3, 9]

private def parts (j : Fin 3) (r : Fin (sizes j)) : Finset (Fin 27) :=
  univ.filter fun a => a.val % sizes j = r.val

private lemma disks :
    ∀ j : Fin 3,
      ∀ a b : Fin 27,
        a < b → (depth (b.val - a.val) ≥ sizes j ↔ a.val % sizes j = b.val % sizes j) :=
  by decide +kernel

private lemma splitCount :
    ∀ j : Fin 3,
      ∀ r : Fin (sizes j),
        (parts j r).card = 27 / sizes j ∧
          ∀ h : Fin 3,
            ((parts j r).filter fun a => (a.val / sizes j) % 3 = h.val).card =
              9 / sizes j :=
  by decide +kernel

private def galOrbit (m r : ℕ) : Finset ℕ :=
  ((range 27).filter fun u => u % 3 ≠ 0).image fun u => u * r % m

private lemma gal :
    ∀ r : Fin 9,
      (galOrbit 9 r.val).card = (if r.val = 0 then 1 else if 3 ∣ r.val then 2 else 6) :=
  by decide +kernel

private lemma diffCount :
    ∀ j : Fin 3,
      ((univ : Finset (Fin 27 × Fin 27)).filter fun ab =>
            ab.1 < ab.2 ∧ depth (ab.2.val - ab.1.val) = sizes j).card =
        ![243, 81, 27] j :=
  by decide +kernel

private lemma digits :
    ∀ u : Fin 27,
      u.val % 3 ≠ 0 →
        ∀ a : Fin 27,
          ∀ j : Fin 3,
            let m := sizes j
            let r := a.val % m
            let b := u.val * a.val % 27
            b % m = u.val * r % m ∧
              (b / m) % 3 = (u.val * (a.val / m) + (u.val * r) / m) % 3 :=
  by decide +kernel

/-- **Separating the twenty-seventh roots of unity at three.**
On the projective line over $K=\mathbf Q_3(\zeta)$, take the sections $0,\infty$
and $x=\zeta^a$ for $0\le a<27$, where $\zeta$ is a primitive $27$th root.
Normalize the valuation by $v(\zeta-1)=1$. The Eisenstein polynomial
$\Phi_{27}(1+T)=(1+T)^{18}+(1+T)^9+1$ gives $v(3)=18$ and residue field
$\mathbf F_3$. Use the valuation product law, the law for a sum of unequal valuations,
and the test that a nonzero residue is a unit. For $a<b$ one obtains
$v(\zeta^b-\zeta^a)=3^{v_3(b-a)}$: the depths $1,3,9$ occur $243,81,27$ times.

Use the disk blow-up description of the projective line: retain a rational component
with at least three special points, and use the difference of depths as the node thickness.
The original component separates $0,\infty$ and the disk of all roots. At depths
$1,3,9$ the disks are congruence classes modulo $1,3,9$, each with three outgoing
directions. In the class $a=r\pmod{3^j}$, $0\le r<3^j$, the residue of
$(x/\zeta^r-1)/(\zeta^{3^j}-1)$ is $(a-r)/3^j\pmod3$. Multiplying the exponent
by a unit $u$ sends $r$ to $ur\bmod 3^j$ and changes the next digit $d$ to
$ud+\lfloor ur/3^j\rfloor\pmod3$. The depth-nine disk orbits have sizes $1,2,6$.
There are $14$ components and $13$ internal edges. One edge has thickness one,
three have thickness two, and nine have thickness six. Resolving a node of thickness
$\ell$ introduces $\ell-1$ rational components, so the regular refinement has $62$.

Source: posed as exercises in A. Obus, [Arizona Winter School 2012 problem sets](https://swc-math.github.io/aws/2012/2012ObusProblemSets.pdf#page=16),
Set 9, Problems 3–5, p. 16. The exercises concern separation by blow-ups; the cyclotomic
configuration, thicknesses and Galois action are derived here. -/
public theorem stable_reduction_tree_of_the_twenty_seventh_roots_of_unity :
    let d (n : ℕ) : ℕ := if 9 ∣ n then 9 else if 3 ∣ n then 3 else 1
    let m : Fin 3 → ℕ := ![1, 3, 9]
    (∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (z : R),
        IsPrimitiveRoot z 27 →
          ∀ (red : R →+* ZMod 3),
            red z = 1 →
              ∀ v : R → ℕ,
                (∀ x, red x ≠ 0 → v x = 0) →
                  (∀ x y : R, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y) →
                    (∀ x y : R, x ≠ 0 → y ≠ 0 → v x < v y → v (x + y) = v x) →
                      v 3 = 18 →
                        v (z - 1) = 1 →
                          ∀ a b : Fin 27,
                            a < b → v (z ^ b.val - z ^ a.val) = d (b.val - a.val)) ∧
      (∀ (R : Type) [CommRing R] (z : R) (red : R →+* ZMod 3),
          red z = 1 →
            ∀ j u : ℕ,
              (z ^ j) ^ u - 1 = (∑ i ∈ range u, (z ^ j) ^ i) * (z ^ j - 1) ∧
                red (∑ i ∈ range u, (z ^ j) ^ i) = (u : ZMod 3)) ∧
        (∀ j : Fin 3,
            ((univ : Finset (Fin 27 × Fin 27)).filter fun a =>
                  a.1 < a.2 ∧ d (a.2.val - a.1.val) = m j).card =
              ![243, 81, 27] j) ∧
          (∀ j : Fin 3,
              ∀ a b : Fin 27,
                a < b → (d (b.val - a.val) ≥ m j ↔ a.val % m j = b.val % m j)) ∧
            (∀ j : Fin 3,
                ∀ r : Fin (m j),
                  let S := (univ : Finset (Fin 27)).filter fun a => a.val % m j = r.val
                  S.card = 27 / m j ∧
                    ∀ h : Fin 3,
                      (S.filter fun a => (a.val / m j) % 3 = h.val).card = 9 / m j) ∧
              (∀ u : Fin 27,
                  u.val % 3 ≠ 0 →
                    ∀ a : Fin 27,
                      ∀ j : Fin 3,
                        let M := m j
                        let r := a.val % M
                        let b := u.val * a.val % 27
                        b % M = u.val * r % M ∧
                          (b / M) % 3 = (u.val * (a.val / M) + (u.val * r) / M) % 3) ∧
                (∀ r : Fin 9,
                    (((range 27).filter fun u => u % 3 ≠ 0).image fun u =>
                          u * r.val % 9).card =
                      (if r.val = 0 then 1 else if 3 ∣ r.val then 2 else 6)) ∧
                  (∑ j, m j) = 13 ∧
                    1 + (∑ j, m j) = 14 ∧
                      1 + (∑ j, m j * (![1, 2, 6] : Fin 3 → ℕ) j) = 62 := by
  intro d m
  refine
    ⟨fun R _ _ _ => @arithmetic R _ _ _, ?_, diffCount, disks, splitCount, digits, gal, by
      decide, by decide, by decide⟩
  intro R _ z red hz j u; exact ⟨(geom_sum_mul _ _).symm, by simp [hz]⟩


end CyclotomicDiskTree
