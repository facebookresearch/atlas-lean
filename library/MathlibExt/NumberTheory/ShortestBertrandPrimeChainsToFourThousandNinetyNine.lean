/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ElkiesBertrand
open Finset
public abbrev V := Fin 4100
public abbrev I := Fin 14
public def prev (q : V) := univ.filter (fun p : V => p.val.Prime ∧ q.val.Prime ∧ p < q ∧
    q.val < 2*p.val)
@[expose] public def Walk : ℕ → V → V → Type
  | 0, p, q => PLift (p = q ∧ p.val.Prime)
  | k+1, p, q => (v : ↥(prev q)) × Walk k p v.val
private instance walkFin (k : ℕ) (p q : V) : Finite (Walk k p q) := by
  induction k generalizing q with
  | zero => exact inferInstanceAs (Finite (PLift _))
  | succ k ih =>
    change Finite ((v : ↥(prev q)) × Walk k p v.val)
    let (v : ↥(prev q)) : Finite (Walk k p v.val) := ih _
    infer_instance
public def low : I → ℕ := ![2, 3, 5, 7, 11, 19, 37, 71, 137, 263, 521, 1031, 2053, 4099]
public def high : I → ℕ := ![2, 3, 5, 7, 13, 23, 43, 83, 163, 317, 631, 1259, 2503, 4099]
public def sizes : I → ℕ := ![1, 1, 1, 1, 2, 2, 3, 4, 6, 11, 18, 33, 59, 1]
private def vs0 : List V := [2]
private def vs1 : List V := [3]
private def vs2 : List V := [5]
private def vs3 : List V := [7]
private def vs4 : List V := [11, 13]
private def vs5 : List V := [19, 23]
private def vs6 : List V := [37, 41, 43]
private def vs7 : List V := [71, 73, 79, 83]
private def vs8 : List V := [137, 139, 149, 151, 157, 163]
private def vs9 : List V := [263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]
private def vs10 : List V := [521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601,
    607, 613, 617, 619, 631]
private def vs11 : List V := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
    1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201,
      1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259]
private def vs12 : List V := [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113,
    2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243,
      2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347,
      2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441,
      2447, 2459, 2467, 2473, 2477, 2503]
private def vs13 : List V := [4099]
private def vs : I → List V := ![vs0, vs1, vs2, vs3, vs4, vs5, vs6, vs7, vs8, vs9, vs10, vs11,
    vs12, vs13]
public def vertices (i : I) : Finset V := (vs i).toFinset
private lemma verts_mem (i : I) (q : V) : q ∈ vertices i ↔ q ∈ vs i := List.mem_toFinset
private def primeTest (n : ℕ) := if n ≤ 64 then decide n.Prime else decide
    (n.Coprime 117288381359406970983270)
private lemma testPrime (n : ℕ) (bd : n < 4100) : primeTest n = true ↔ n.Prime := by
  unfold primeTest; split
  · simp
  · rename_i hn
    rw [decide_eq_true_eq, ← (show primorial 64 = 117288381359406970983270 by decide +kernel)]
    constructor
    · intro co; by_contra np
      have mp := Nat.minFac_prime (show n ≠ 1 by omega)
      have sq := Nat.minFac_sq_le_self (by omega : 0 < n) np
      have sm : n.minFac ≤ 64 := by nlinarith
      exact mp.ne_one (Nat.eq_one_of_dvd_coprimes co (Nat.minFac_dvd n)
        (mp.dvd_primorial_iff.mpr sm))
    · intro hp; exact hp.coprime_iff_not_dvd.mpr (fun dv => hn (hp.dvd_primorial_iff.mp dv))
private lemma eligible (i : I) (q : V) : q ∈ vertices i ↔ q.val.Prime ∧ low i ≤ q.val ∧
    q.val ≤ high i := by
  rw [verts_mem]; constructor
  · intro h
    have cert : ∀ i : I, (vs i).all (fun q => decide
        (primeTest q.val = true ∧ low i ≤ q.val ∧ q.val ≤ high i)) = true := by decide +kernel
    have v := of_decide_eq_true (List.all_eq_true.mp (cert i) q h)
    exact ⟨(testPrime q.val q.isLt).mp v.1,v.2⟩
  · rintro ⟨hp,l,h⟩; let n := q.val-low i
    have bd : n < high i+1-low i := by dsimp [n]; omega
    have e : low i+n = q.val := by dsimp [n]; omega
    have v := (by decide +kernel : ∀ (i : I) (n : Fin (high i+1-low i)),
      primeTest (low i+n.val) = true → (vs i).contains (Fin.ofNat 4100 (low i+n.val)) = true)
        i ⟨n,bd⟩
    change primeTest (low i+n) = true → _ at v
    have vv := v (e.symm ▸ (testPrime q.val q.isLt).mpr hp)
    have eq : Fin.ofNat 4100 (low i+n) = q := by
      apply Fin.ext; rw [Fin.val_ofNat, e]; exact Nat.mod_eq_of_lt q.isLt
    exact List.contains_iff_mem.mp (eq ▸ vv)
private lemma edge (p q : V) : p ∈ prev q ↔ p.val.Prime ∧ q.val.Prime ∧ p < q ∧
    q.val < 2*p.val := by
  simp [prev]
private def level (k : ℕ) : I := Fin.ofNat 14 k
private lemma upperGap (j : Fin 13) (q : V) (h : q.val.Prime) (lt : q.val < 2 * high j.castSucc) :
    q.val ≤ high j.succ := by
  by_contra! n; let z := q.val - (high j.succ+1)
  have B : z < min 4100 (2*high j.castSucc) - (high j.succ+1) := by dsimp [z]; have := q.isLt; omega
  have bad := (by decide +kernel : ∀ (j : Fin 13) (z : Fin (min 4100
    (2*high j.castSucc)-(high j.succ+1))),
    ¬(high j.succ+1+z.val).Prime) j ⟨z,B⟩
  exact bad ((show high j.succ+1+z=q.val by dsimp [z]; omega).symm ▸ h)
private lemma lowerGap (j : Fin 13) (p : V) (h : p.val.Prime) (lt : low j.succ < 2 * p.val) :
    low j.castSucc ≤ p.val := by
  by_contra! n
  let z := p.val - (low j.succ/2+1)
  have B : z < low j.castSucc - (low j.succ/2+1) := by dsimp [z]; omega
  have bad := (by decide +kernel : ∀ (j : Fin 13) (z : Fin (low j.castSucc-(low j.succ/2+1))),
    ¬(low j.succ/2+1+z.val).Prime) j ⟨z,B⟩
  exact bad ((show low j.succ/2+1+z=p.val by dsimp [z]; omega).symm ▸ h)
private lemma front (k : ℕ) (hk : k < 14) (q : V) (w : Walk k 2 q) :
    q.val.Prime ∧ q.val ≤ high ⟨k,hk⟩ := by
  induction k generalizing q with
  | zero => rcases w.down with ⟨rfl,h⟩; exact ⟨h,show 2 ≤ 2 by decide⟩
  | succ k ih =>
    obtain ⟨v,z⟩ := w; have E := (edge ..).mp v.property
    have d := ih (by omega) v.val z
    exact ⟨E.2.1,upperGap ⟨k,by omega⟩ q E.2.1 (lt_of_lt_of_le E.2.2.2 (Nat.mul_le_mul_left 2 d.2))⟩
private lemma backwards (k : ℕ) (j : I) (hk : j.val + k < 14) (p q : V)
    (w : Walk k p q) (hq : low ⟨j.val + k, hk⟩ ≤ q.val) : low j ≤ p.val := by
  induction k generalizing q with
  | zero => rcases w.down with ⟨rfl,_⟩; exact hq
  | succ k ih =>
    obtain ⟨v,z⟩ := w; have E := (edge ..).mp v.property
    have h := lowerGap ⟨j.val+k,by omega⟩ v.val E.1 (lt_of_le_of_lt hq E.2.2.2)
    exact ih (by omega) _ z h
private def prepend {p r : V} (ed : p ∈ prev r) {q : V} {d : ℕ} (v : Walk d r q) : Walk
    (d+1) p q := by
  induction d generalizing q with
  | zero => obtain ⟨rfl,_⟩ := v.down; exact ⟨⟨p,ed⟩,⟨rfl,((edge ..).mp ed).1⟩⟩
  | succ d ih => obtain ⟨a,v⟩ := v; exact ⟨a,ih v⟩
set_option maxRecDepth 8192 in
-- Follow a prime from each admissible position to the prescribed endpoint.
private lemma onward (j : I) (q : V) (hq : q ∈ vertices j) : Nonempty (Walk (13-j.val) q 4099) := by
  generalize hd : 13-j.val = d
  induction d generalizing j q with
  | zero =>
    have jj : j = 13 := by apply Fin.ext; have := j.isLt; omega
    subst j; have H := (eligible ..).mp hq
    have eq : q = 4099 := by
      apply Fin.ext; change q.val = 4099; have h : 4099 ≤ q.val := H.2.1; have := q.isLt; omega
    subst q; exact ⟨⟨rfl,H.1⟩⟩
  | succ d ih =>
    let t : Fin 13 := ⟨j.val,by omega⟩
    have E := (by decide +kernel : ∀ t : Fin 13, (vs t.castSucc).all
      (fun p => (vs t.succ).any (fun q => decide (p < q ∧ q.val < 2*p.val))) = true) t
    obtain ⟨r,hr,both⟩ := List.any_eq_true.mp (List.all_eq_true.mp E q ((verts_mem ..).mp hq))
    have hr := (verts_mem ..).mpr hr
    have ed := (edge ..).mpr ⟨((eligible ..).mp hq).1, ((eligible ..).mp hr).1,
      of_decide_eq_true both⟩
    obtain ⟨v⟩ := ih t.succ r hr (by dsimp [t]; omega)
    exact ⟨prepend ed v⟩
private def W0 : Array ℕ :=
  #[1]
private def W1 : Array ℕ :=
  #[1]
private def W2 : Array ℕ :=
  #[1]
private def W3 : Array ℕ :=
  #[1]
private def W4 : Array ℕ :=
  #[1,0,1]
private def W5 : Array ℕ :=
  #[2,0,0,0,1]
private def W6 : Array ℕ :=
  #[3,0,0,0,1,0,1]
private def W7 : Array ℕ :=
  #[5,0,5,0,0,0,0,0,2,0,0,0,1]
private def W8 : Array ℕ :=
  #[13,0,13,0,0,0,0,0,0,0,0,0,3,0,3,0,0,0,0,0,3,0,0,0,0,0,1]
private def W9 : Array ℕ :=
  #[36,0,0,0,0,0,36,0,36,0,0,0,0,0,23,0,0,0,10,0,10,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,
    0,0,0,0,0,4,0,0,0,4,0,4,0,0,0,1]
private def W10 : Array ℕ :=
  #[174,0,174,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,102,0,0,0,0,0,66,0,0,0,0,0,0,0,0,0,43,0,0,
    0,0,0,33,0,0,0,0,0,23,0,23,0,0,0,0,0,23,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,13,0,0,0,0,0,
    13,0,13,0,0,0,0,0,13,0,0,0,0,0,13,0,0,0,9,0,9,0,0,0,0,0,0,0,0,0,0,0,1]
private def W11 : Array ℕ :=
  #[758,0,758,0,0,0,0,0,758,0,0,0,0,0,0,0,0,0,410,0,410,0,0,0,0,0,0,0,0,0,410,0,410,0,0,0,
    0,0,410,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,308,0,0,0,308,0,308,0,0,0,242,0,0,0,0,0,242,
    0,0,0,0,0,242,0,0,0,0,0,0,0,199,0,0,0,0,0,199,0,0,0,0,0,166,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,120,0,120,0,0,0,0,0,0,0,0,0,97,0,0,0,0,0,0,0,97,0,0,0,0,0,0,0,0,0,84,
    0,0,0,0,0,71,0,0,0,0,0,71,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,45,0,0,0,32,0,0,0,0,
    0,32,0,0,0,0,0,19,0,19,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1]
private def W12 : Array ℕ :=
  #[7415,0,0,0,0,0,0,0,0,0,6657,0,0,0,0,0,5899,0,0,0,0,0,0,0,0,0,0,0,5141,0,5141,0,0,0,
    5141,0,5141,0,0,0,0,0,0,0,0,0,4731,0,0,0,0,0,0,0,0,0,0,0,4321,0,4321,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,3501,0,3501,0,0,0,0,0,3501,0,0,0,3091,0,3091,0,0,0,0,0,0,0,0,0,3091,0,0,
    0,0,0,0,0,3091,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2783,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,1925,0,0,0,1683,0,0,0,0,0,1683,0,0,0,0,0,0,0,1441,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,1242,0,1242,0,0,0,1242,0,0,0,0,0,0,0,1043,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,877,0,
    877,0,0,0,877,0,0,0,0,0,0,0,877,0,0,0,0,0,877,0,0,0,0,0,877,0,0,0,877,0,0,0,0,0,0,0,0,
    0,0,0,637,0,637,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,540,0,0,0,0,0,540,0,540,0,0,
    0,0,0,443,0,0,0,443,0,0,0,0,0,443,0,0,0,0,0,0,0,0,0,0,0,0,0,359,0,0,0,0,0,288,0,0,0,
    288,0,288,0,0,0,0,0,217,0,0,0,217,0,0,0,0,0,217,0,0,0,0,0,0,0,0,0,0,0,159,0,0,0,0,0,
    159,0,0,0,0,0,159,0,0,0,0,0,0,0,0,0,0,0,0,0,82,0,0,0,82,0,0,0,0,0,50,0,0,0,0,0,0,0,0,
    0,0,0,31,0,0,0,0,0,0,0,12,0,0,0,0,0,12,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,1]
private def W13 : Array ℕ :=
  #[104044]
private def weight (j : I) (q : V) := ((![W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11,
    W12, W13] : I → Array ℕ) j).getD (q.val-low j) 0
set_option maxRecDepth 8192 in
-- The terminal prime is 4099; sum over the smaller admissible predecessor sets.
private lemma counts (k : ℕ) (hk : k < 14) (q : V) (hq : q ∈ vertices ⟨k, hk⟩) :
    Nat.card (Walk k 2 q) = weight ⟨k,hk⟩ q := by
  induction k generalizing q with
  | zero =>
    have H := (eligible ..).mp hq; have lo : 2 ≤ q.val := H.2.1; have hi : q.val ≤ 2 := H.2.2
    have eq : q = 2 := by apply Fin.ext; omega
    subst q; change Nat.card (PLift _) = 1
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨rfl,by decide⟩⟩⟩
  | succ k ih =>
    let t : Fin 13 := ⟨k,by omega⟩; have L := (eligible ..).mp hq
    change Nat.card ((v : ↥(prev q)) × Walk k 2 v.val) = _
    rw [Nat.card_sigma]
    rw [Finset.sum_coe_sort (prev q) (fun v : V => Nat.card (Walk k 2 v))]
    let S := (vertices t.castSucc).filter (fun p => p ∈ prev q)
    have eq : ∑ p ∈ prev q, Nat.card (Walk k 2 p) = ∑ p ∈ S, Nat.card (Walk k 2 p) := by
      symm; apply sum_subset (fun _ h => (mem_filter.mp h).2)
      intro p hp notS
      by_contra nz; obtain ⟨⟨w⟩,_⟩ := Nat.card_ne_zero.mp nz
      have fr := front k (by omega) p w
      have lo := lowerGap t p fr.1 (lt_of_le_of_lt L.2.1 ((edge ..).mp hp).2.2.2)
      exact notS (mem_filter.mpr ⟨(eligible ..).mpr ⟨fr.1,lo,fr.2⟩,hp⟩)
    rw [eq]; calc
      _ = ∑ p ∈ S, weight t.castSucc p := sum_congr rfl (fun p h => ih (by omega) p
        (mem_filter.mp h).1)
      _ = weight t.succ q := by
        have nums := (by decide +kernel : ∀ t : Fin 13, (vs t.succ).all (fun q => decide
          ((∑ p ∈ (vertices t.castSucc).filter (fun p => p < q ∧ q.val < 2*p.val),
            weight t.castSucc p) = weight t.succ q)) = true) t
        have target := of_decide_eq_true (List.all_eq_true.mp nums q ((verts_mem ..).mp hq))
        rw [←target]; apply sum_congr _ (fun _ _ => rfl); ext p
        simp only [S, mem_filter, edge]
        constructor
        · rintro ⟨a,_,_,b,c⟩; exact ⟨a,b,c⟩
        · rintro ⟨a,b,c⟩; exact ⟨a,((eligible ..).mp a).1,L.1,b,c⟩
public def occurs (j : I) (p : V) := Nonempty (Walk j.val 2 p) ∧ Nonempty (Walk (13-j.val) p 4099)
private lemma positions (j : I) (p : V) : occurs j p ↔ p ∈ vertices j := by
  constructor
  · rintro ⟨⟨a⟩,⟨b⟩⟩; have f := front j.val j.isLt p a
    have lowBound := backwards (13-j.val) j (by have := j.isLt; omega) p 4099 b (by
      have eq : j.val + (13-j.val) = 13 := by have := j.isLt; omega
      simp only [eq]; exact (show 4099 ≤ 4099 by decide))
    exact (eligible j p).mpr ⟨f.1,lowBound,f.2⟩
  · intro v; refine ⟨(Nat.card_pos_iff.mp ?_).1,onward j p v⟩
    rw [counts j.val j.isLt p v]
    exact of_decide_eq_true (List.all_eq_true.mp ((by decide +kernel : ∀ j : I,
      (vs j).all (fun z => decide (0 < weight j z)) = true) j) p ((verts_mem ..).mp v))
end ElkiesBertrand
open ElkiesBertrand

/-- **The shortest Bertrand prime chains from 2 to 4099.**
A chain starts at 2, ends at 4099, and has strictly increasing primes, each less than twice
its predecessor. Its minimum length is 13 transitions; exactly 104044 chains have this length.
At each position the possible primes form the full prime interval between its endpoints:
$[2,2],[3,3],[5,5],[7,7],[11,13],[19,23],[37,43],[71,83],[137,163],[263,317],[521,631]$,
$[1031,1259],[2053,2503],[4099,4099]$. The numbers of primes possible at positions
0, …, 13 are 1, 1, 1, 1, 2, 2, 3, 4, 6, 11, 18, 33, 59 and 1; the number is 1 exactly at
positions 0 to 3 and 13, whose primes are 2, 3, 5, 7 and 4099.

Source: Noam Elkies, *Čebyšev (and von Mangoldt and Stirling)*, [discussion after
Exercise 2, p. 4](https://people.math.harvard.edu/~elkies/M229.20/chebi.pdf#page=4).
Elkies discusses such chains in connection with Bertrand’s postulate and fixes no endpoint;
the endpoint 4099 is our choice, and the minimum, multiplicity and intermediate primes are
derived here. -/
public theorem the_shortest_bertrand_prime_chains_from_2_to_4099 :
    (∀ k : Fin 13, IsEmpty (Walk k.val 2 4099)) ∧
    Nat.card (Walk 13 2 4099) = 104044 ∧
    (∀ (j : I) (p : V), occurs j p ↔ p.val.Prime ∧ low j ≤ p.val ∧ p.val ≤ high j) ∧
    (∀ (j : I), Nat.card {p : V // occurs j p} = sizes j ∧
      (Nat.card {p : V // occurs j p} = 1 ↔ j.val ≤ 3 ∨ j.val = 13)) := by
  have hv (j : I) : Nat.card {p : V // occurs j p} = (vertices j).card :=
    (Nat.card_congr (Equiv.subtypeEquivRight (positions j))).trans (Nat.card_eq_finsetCard _)
  have hc : ∀ j : I, (vertices j).card = sizes j ∧
      ((vertices j).card = 1 ↔ j.val ≤ 3 ∨ j.val = 13) := by decide +kernel
  have mem : (4099 : V) ∈ vertices 13 := (eligible ..).mpr
    ⟨(testPrime 4099 (by decide)).mp (by decide +kernel), le_rfl, le_rfl⟩
  refine ⟨?_, (counts 13 (by decide) 4099 mem).trans (by decide +kernel),
    fun j p => (positions j p).trans (eligible j p),
    fun j => by rw [hv j]; exact hc j⟩
  intro k; constructor; intro w; have H := (front k.val (by omega) 4099 w).2
  have lt := (by decide +kernel : ∀ k : Fin 13, high k.castSucc < 4099) k
  exact (Nat.not_lt_of_ge H) lt
end MetaMathlibExt
