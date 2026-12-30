/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.VarietyIdentitiesSharedDefs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.RingTheory.NonUnitalSubring.Basic

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Higher-degree identities in a finite ring

Cutting out a nonzero idempotent from the ring of polynomial functions replaces each variable
by itself modulo long words. Once no such idempotent remains, repetition of a partial product
forces the product to vanish in each coordinate.
-/

namespace MathlibExt.Algebra.FiniteRingFiniteBasis

private def pos {R : Type} [Mul R] (a : R) : ℕ → R
  | 0 => a
  | k + 1 => a * pos a k

private theorem mul_pos {R : Type} [Semigroup R] (a : R) (i j : ℕ) :
    pos a i * pos a j = pos a (i + (j + 1)) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    rw [Nat.succ_add, pos, pos, mul_assoc, ih]

private theorem idem_power {R : Type} [Semigroup R] [Finite R] (a : R) :
    ∃ k, pos a k * pos a k = pos a k := by
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber (pos a)
  let s := (pos a) ⁻¹' {b}
  have hs : s.Infinite := Set.infinite_coe_iff.mp hb
  obtain ⟨i, hi⟩ := hs.nonempty
  obtain ⟨j, hj, hlt⟩ := hs.exists_notMem_finset (Finset.range (2 * i + 3))
  simp only [Finset.mem_range, not_lt] at hlt
  let k := j - i - 1
  have hfix (t : ℕ) (ht : i ≤ t) : pos a t * pos a k = pos a t := by
    induction t, ht using Nat.le_induction with
    | base =>
      rw [mul_pos, show i + (k + 1) = j by dsimp [k]; omega]
      exact Eq.trans (show pos a j = b from hj) (show pos a i = b from hi).symm
    | succ t ht ih => simp only [pos, mul_assoc, ih]
  exact ⟨k, hfix k (by dsimp [k]; omega)⟩

private theorem map_pos {R S : Type} [Semigroup R] [Semigroup S] (f : R →ₙ* S) (a : R)
    (n : ℕ) : f (pos a n) = pos (f a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pos, map_mul, ih]

private theorem no_fix {R : Type} [NonUnitalRing R] {a t : R} (ht : ∃ k, pos t k = 0)
    (hfix : a * t = a) : a = 0 := by
  have fixed (k : ℕ) : a * pos t k = a := by
    induction k with
    | zero => exact hfix
    | succ k ih => simpa only [pos, ← mul_assoc, hfix] using ih
  obtain ⟨k, hk⟩ := ht
  simpa only [hk, mul_zero] using (fixed k).symm

private noncomputable def reach {R : Type} [NonUnitalRing R] [Fintype R]
    (H : NonUnitalSubring R) (a : R) : Finset R := by
  classical
  exact Finset.univ.filter (fun b => b = a ∨ ∃ t ∈ H, a * t = b)

private theorem reach_drop {R : Type} [NonUnitalRing R] [Fintype R] (H : NonUnitalSubring R)
    (nil : ∀ t ∈ H, ∃ k, pos t k = 0) {a t : R} (ha : a ≠ 0) (ht : t ∈ H) :
    (reach H (a * t)).card < (reach H a).card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro b hb
    simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rcases hb with rfl | ⟨u, hu, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
    · exact Or.inr ⟨t * u, H.mul_mem ht hu, (mul_assoc a t u).symm⟩
  · intro he
    have mem : a ∈ reach H a := by simp [reach]
    rw [← he] at mem
    simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at mem
    apply ha
    rcases mem with hv | ⟨u, hu, hv⟩
    · exact no_fix (nil t ht) hv.symm
    · exact no_fix (nil (t * u) (H.mul_mem ht hu)) ((mul_assoc a t u).symm.trans hv)

private theorem fold_zero {R : Type} [NonUnitalRing R] (l : List R) : l.foldl (· * ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih => simpa only [List.foldl_cons, zero_mul] using ih

private theorem nil_product {R : Type} [NonUnitalRing R] [Fintype R] (H : NonUnitalSubring R)
    (nil : ∀ t ∈ H, ∃ k, pos t k = 0) (l : List R) (hl : ∀ t ∈ l, t ∈ H) (a : R)
    (bound : (reach H a).card ≤ l.length + 1) : l.foldl (· * ·) a = 0 := by
  classical
  by_cases ha : a = 0
  · simpa only [ha] using fold_zero l
  have hzero : (0 : R) ∈ reach H a := by
    simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨0, H.zero_mem, mul_zero a⟩
  have hboth : ({0, a} : Finset R) ⊆ reach H a := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hzero
    · obtain rfl := Finset.mem_singleton.mp hb
      simp [reach]
  cases l with
  | nil =>
    have hc := Finset.card_le_card hboth
    simp [Ne.symm ha] at hc
    simp at bound
    omega
  | cons t l =>
    apply nil_product H nil l (fun u hu => hl u (List.mem_cons_of_mem _ hu)) (a * t)
    have hlt := reach_drop H nil ha (hl t List.mem_cons_self)
    simp only [List.length_cons] at bound
    omega
termination_by l.length

/-- **A bound for products in finite images of rings without nonzero idempotents.** Let $S$ and
$A$ be finite associative rings, not necessarily unital. If zero is the only idempotent of $S$,
then under any ring homomorphism from $S$ to $A$, every product of at least $|A|$ factors maps
to zero. There need be no bound on the size of $S$ in terms of $|A|$.

Source: [A. A. Iskander, *The radical in ring varieties* (§2, Lemma 5)][iskander1977radical]
relates a nilpotence bound $e$ to a degree-raising identity. The estimate $e=|A|$ for a finite
image is proved here by counting the successively smaller sets of right multiples. -/
public theorem map_product_eq_zero_of_only_zero_idempotent (S A : Type) [NonUnitalRing S]
    [NonUnitalRing A] [Finite S] [Finite A] (f : S →ₙ+* A) (hn : ∀ u : S, u * u = u → u = 0)
    (a : S) (l : List S) (hlen : Nat.card A ≤ l.length + 1) : f (l.foldl (· * ·) a) = 0 := by
  classical
  let instF : Fintype A := Fintype.ofFinite A
  have nil (t : A) (ht : t ∈ f.range) : ∃ k, pos t k = 0 := by
    obtain ⟨v, rfl⟩ := ht
    obtain ⟨k, hk⟩ := idem_power v
    exact ⟨k, (map_pos f.toMulHom v k).symm.trans ((congrArg f (hn _ hk)).trans (map_zero f))⟩
  have he (b : S) (m : List S) : f (m.foldl (· * ·) b) = (m.map f).foldl (· * ·) (f b) := by
    induction m generalizing b with
    | nil => rfl
    | cons t m ih => simp only [List.map_cons, List.foldl_cons, ih, map_mul]
  rw [he]
  apply nil_product f.range nil _ (fun t ht => ?_) (f a)
  · rw [List.length_map]
    rw [Nat.card_eq_fintype_card] at hlen
    exact (Finset.card_le_univ _).trans hlen
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ht
    exact ⟨b, rfl⟩

private abbrev Poly (ι : Type) := MonoidAlgebra ℤ (FreeSemigroup ι)

private def Long {ι : Type} (n : ℕ) (f : Poly ι) := ∀ m ∈ f.coeff.support, n ≤ m.length

private theorem long_mul {ι : Type} {i j : ℕ} {f g : Poly ι} (hf : Long i f) (hg : Long j g) :
    Long (i + j) (f * g) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp (MonoidAlgebra.support_coeff_mul_subset f g hm)
  rw [FreeSemigroup.length_mul]
  exact Nat.add_le_add (hf a ha) (hg b hb)

private theorem pos_long {ι : Type} (f : Poly ι) (n : ℕ) : Long (n + 1) (pos f n) := by
  have one (v : Poly ι) : Long 1 v := fun m _ => Nat.succ_le_succ (Nat.zero_le _)
  induction n with
  | zero => exact one f
  | succ n ih => simpa only [Nat.add_comm 1, pos] using long_mul (one f) ih

private noncomputable def longIdeal (ι : Type) (n : ℕ) : TwoSidedIdeal (Poly ι) := by
  classical
  apply TwoSidedIdeal.mk' {f | Long n f}
  · intro m hm
    simp at hm
  · intro f g hf hg m hm
    obtain h | h := Finset.mem_union.mp (Finsupp.support_add hm)
    · exact hf m h
    · exact hg m h
  · intro f hf m hm
    exact hf m (by simpa using hm)
  · intro f g hg
    change Long n (f * g)
    simpa only [Nat.zero_add] using long_mul (f := f) (fun _ _ => Nat.zero_le _) hg
  · intro f g hf
    change Long n (f * g)
    simpa only [Nat.add_zero] using long_mul (g := g) hf (fun _ _ => Nat.zero_le _)

private theorem mem_longIdeal {ι : Type} {f : Poly ι} {n : ℕ} : f ∈ longIdeal ι n ↔ Long n f :=
  TwoSidedIdeal.mem_mk' ..

private def annihilate {T : Type} [NonUnitalRing T] (e : T) : NonUnitalSubring T where
  carrier := {x | e * x = 0}
  zero_mem' := mul_zero e
  add_mem' {x y} hx hy := by
    change e * x = 0 at hx
    change e * y = 0 at hy
    exact (mul_add e x y).trans (by rw [hx, hy, add_zero])
  neg_mem' {x} hx := by
    change e * x = 0 at hx
    exact (mul_neg e x).trans (by rw [hx, neg_zero])
  mul_mem' {x y} hx _ := by
    change e * x = 0 at hx
    exact (mul_assoc e x y).symm.trans (by rw [hx, zero_mul])

private theorem near_nil {ι T : Type} [NonUnitalRing T] [Finite T] (φ : Poly ι →ₙ+* T)
    (surj : Function.Surjective φ) (x : ι → Poly ι) (n : ℕ) :
    ∃ (H : NonUnitalSubring T) (y : ι → Poly ι),
      (∀ e : H, e * e = e → e = 0) ∧ (∀ i, φ (y i) ∈ H) ∧
      ∀ i, (longIdeal ι n).ringCon (y i) (x i) := by
  classical
  let I := longIdeal ι n
  let P (k : ℕ) := ∃ (H : NonUnitalSubring T) (y : ι → Poly ι),
    (H : Set T).ncard = k ∧ (∀ i, φ (y i) ∈ H) ∧ ∀ i, I.ringCon (y i) (x i)
  have ex : ∃ k, P k := ⟨_, ⊤, x, rfl, fun _ => trivial, fun i => I.ringCon.refl _⟩
  obtain ⟨H, y, hc, hy, near⟩ := Nat.find_spec ex
  refine ⟨H, y, ?_, hy, near⟩
  intro u hu
  by_contra hne
  let e : T := u
  have he : e * e = e := congrArg Subtype.val hu
  have hen : e ≠ 0 := fun h => hne (Subtype.ext h)
  let K := H ⊓ annihilate e
  have hlt : (K : Set T) ⊂ (H : Set T) := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨inf_le_left (α := NonUnitalSubring T), ?_⟩
    intro eq
    have bad : e ∈ (K : Set T) := eq.symm ▸ (show e ∈ (H : Set T) from u.property)
    exact hen (he.symm.trans bad.2)
  have rank := Set.ncard_lt_ncard hlt (Set.toFinite _)
  rw [hc] at rank
  apply Nat.find_min ex rank
  obtain ⟨v, hv⟩ := surj e
  let a := pos v n
  have hi (i : ℕ) : pos e i = e := by induction i with
                                       | zero => rfl
                                       | succ i ih => simpa only [pos, ih] using he
  have ha : φ a = e := (map_pos φ.toMulHom v n).trans (hv ▸ hi n)
  have hI : a ∈ I := mem_longIdeal.mpr fun m hm => Nat.le_of_succ_le (pos_long v n m hm)
  refine ⟨K, fun i => y i - a * y i, rfl, ?_, ?_⟩
  · intro i
    rw [map_sub, map_mul, ha]
    exact ⟨H.sub_mem (hy i) (H.mul_mem u.property (hy i)), by
      change e * (φ (y i) - e * φ (y i)) = 0
      rw [mul_sub, ← mul_assoc e e, he, sub_self]⟩
  · intro i
    have rel := I.ringCon.sub (near i) (I.mem_iff _ |>.mp (I.mul_mem_right a (y i) hI))
    simpa only [sub_zero] using rel

private noncomputable def gen {ι : Type} (i : ι) : Poly ι :=
  MonoidAlgebra.ofMagma ℤ _ (FreeSemigroup.of i)

private noncomputable def values (ι A : Type) [NonUnitalRing A] :
    Poly ι →ₙ+* ((ι → A) → A) where
  toFun f x := MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift x) f
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

/-- **Replacing a long monomial by terms of arbitrarily high degree.** Let $A$ be a finite
associative ring, not necessarily unital, and $w$ a nonempty word in a finite alphabet. If the
length of $w$ is at least $|A|$, then for every $n$ there is a polynomial $g$ on that alphabet,
with integer coefficients, with no constant term and with all its monomials of degree at least
$n$, that has the same value as $w$ at every assignment in $A$.

Source: [A. A. Iskander, *The radical in ring varieties* (§2, Lemma 5)][iskander1977radical]
equates vanishing of products of length $e$ in nilpotent members with an identity replacing the
product of $e$ variables by terms of higher degree. The finite-image argument here gives the
threshold $e=|A|$ and representatives of any prescribed minimum degree $n$. -/
public theorem exists_higher_degree_representative (ι A : Type) [Finite ι] [NonUnitalRing A]
    [Finite A] (w : FreeSemigroup ι) (hw : Nat.card A ≤ w.length) (n : ℕ) :
    ∃ g : MonoidAlgebra ℤ (FreeSemigroup ι), (∀ m ∈ g.coeff.support, n ≤ m.length) ∧
      ∀ x : ι → A, MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift x) g = FreeSemigroup.lift x w := by
  let E := values ι A
  let φ := E.rangeRestrict
  obtain ⟨H, y, hnil, hy, near⟩ := near_nil φ E.rangeRestrict_surjective gen n
  let z (i : ι) : H := ⟨φ (y i), hy i⟩
  let zword := FreeSemigroup.lift y w
  let orig := MonoidAlgebra.ofMagma ℤ (FreeSemigroup ι)
  let I := longIdeal ι n
  have agree (m : FreeSemigroup ι) : I.ringCon (FreeSemigroup.lift y m) (orig m) := by
    induction m using FreeSemigroup.recOnMul with
    | ih1 i => exact near i
    | ih2 i m hi hm => simpa only [map_mul] using I.ringCon.mul hi hm
  refine ⟨orig w - zword, mem_longIdeal.mp ((I.rel_iff _ _).mp (I.ringCon.symm (agree w))), ?_⟩
  intro x
  let pt : H →ₙ+* A :=
    { toFun := fun a => a.val.val x, map_zero' := rfl, map_mul' _ _ := rfl, map_add' _ _ := rfl }
  have vanish := map_product_eq_zero_of_only_zero_idempotent H A pt hnil (z w.head) (w.tail.map z)
    (by simpa only [List.length_map, FreeSemigroup.length] using hw)
  have comp : pt.toMulHom.comp (FreeSemigroup.lift z) =
      (MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift x)).toMulHom.comp (FreeSemigroup.lift y) :=
    FreeSemigroup.hom_ext rfl
  have hz : MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift x) zword = 0 := by
    apply (DFunLike.congr_fun comp w).symm.trans
    change pt (w.tail.foldl (fun a i => a * z i) (z w.head)) = 0
    simpa only [List.foldl_map] using vanish
  rw [map_sub, hz, sub_zero]
  exact DFunLike.congr_fun ((MonoidAlgebra.liftMagma ℤ).symm_apply_apply (FreeSemigroup.lift x)) w

open MathlibExt.Algebra.VarietyIdentitiesShared

private def chain (k : ℕ) : FreeSemigroup (Fin (k + 1)) :=
  ⟨0, List.ofFn fun j : Fin k => j.succ⟩

private theorem chain_length (k : ℕ) : (chain k).length = k + 1 := by
  simp [chain, FreeSemigroup.length]

private theorem chain_apply {C : Type} [NonUnitalRing C] (a : C) (l : List C) :
    FreeSemigroup.lift (Fin.cases a l.get) (chain l.length) = l.foldl (· * ·) a := by
  let y : Fin (l.length + 1) → C := Fin.cases a l.get
  have he : (List.ofFn fun i : Fin l.length => i.succ).map y = l := by
    simp [List.map_ofFn, y, Function.comp_def]
  change (List.ofFn fun i : Fin l.length => i.succ).foldl (fun v j => v * y j) a = _
  simpa only [List.foldl_map] using congrArg (List.foldl (· * ·) a) he

private theorem map_eval {ι R C : Type} [NonUnitalRing R] [NonUnitalRing C]
    (h : R →ₙ+* C) (x : ι → R) (f : Poly ι) :
    h (MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift x) f) =
      MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift (h ∘ x)) f := by
  have hm : h.toMulHom.comp (FreeSemigroup.lift x) = FreeSemigroup.lift (h ∘ x) :=
    FreeSemigroup.hom_ext rfl
  change h (∑ i ∈ f.coeff.support, f.coeff i • FreeSemigroup.lift x i) =
    ∑ i ∈ f.coeff.support, f.coeff i • FreeSemigroup.lift (h ∘ x) i
  simp only [map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ => congrArg (f.coeff i • ·) (DFunLike.congr_fun hm i)

private noncomputable abbrev ev {ι R : Type} [NonUnitalRing R] (x : ι → R) :=
  MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift x)

private def appendProducts {R : Type} [NonUnitalRing R] (r : List R) : R →+ R :=
  AddMonoidHom.mk' (fun a => r.foldl (· * ·) a) fun a b => by
    induction r generalizing a b with
    | nil => rfl
    | cons v l ih => simp only [List.foldl_cons, add_mul, ih]

private theorem shift_bound {R : Type} [NonUnitalRing R] (k d : ℕ) (g : Poly (Fin (k + 1)))
    (long : Long (k + 2) g) (law : ∀ x : Fin (k + 1) → R, FreeSemigroup.lift x (chain k) = ev x g)
    (next : ∀ (a : R) (l : List R), d + 1 ≤ l.length → l.foldl (· * ·) a = 0) (hkd : k ≤ d)
    (a : R) (l : List R) (hl : d ≤ l.length) : l.foldl (· * ·) a = 0 := by
  have can (p : List R) (hp : p.length = k) : ∃ x : Fin (k + 1) → R,
      FreeSemigroup.lift x (chain k) = p.foldl (· * ·) a := by
    subst k
    exact ⟨_, chain_apply a p⟩
  have hle := hkd.trans hl
  obtain ⟨x, hx⟩ := can (l.take k) (by simp [List.length_take, hle])
  let tail := l.drop k
  rw [← List.take_append_drop k l, List.foldl_append, ← hx, law]
  change appendProducts tail (∑ m ∈ g.coeff.support, g.coeff m • FreeSemigroup.lift x m) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  rw [map_zsmul]
  suffices hz : appendProducts tail (FreeSemigroup.lift x m) = 0 by rw [hz, smul_zero]
  have hlong := long m hm
  change k + 2 ≤ m.tail.length + 1 at hlong
  have h := next (x m.head) ((m.tail.map x) ++ tail) (by
    simp only [List.length_append, List.length_map, tail, List.length_drop]
    omega)
  rw [List.foldl_append, List.foldl_map] at h
  exact h

private theorem shorten {R : Type} [NonUnitalRing R] (k : ℕ) (g : Poly (Fin (k + 1)))
    (long : Long (k + 2) g) (law : ∀ x : Fin (k + 1) → R, FreeSemigroup.lift x (chain k) = ev x g)
    (N : ℕ) (nil : ∀ (a : R) (l : List R), N ≤ l.length → l.foldl (· * ·) a = 0) :
    ∀ (a : R) (l : List R), k ≤ l.length → l.foldl (· * ·) a = 0 := by
  have descent (j : ℕ) (h : ∀ (a : R) (l : List R), k + j ≤ l.length → l.foldl (· * ·) a = 0) :
      ∀ (a : R) (l : List R), k ≤ l.length → l.foldl (· * ·) a = 0 := by
    induction j with
    | zero => exact h
    | succ j ih => exact ih (shift_bound k (k + j) g long law h (by omega))
  exact descent N fun a l h => nil a l (by omega)

private theorem eval_substitute_gen {ι κ R : Type} [NonUnitalRing R] (j : ι → κ)
    (x : κ → R) (f : Poly ι) : ev x (ev (fun i => gen (j i)) f) = ev (x ∘ j) f := by
  have e : (ev x).comp (ev (fun i => gen (j i))) = ev (x ∘ j) := by
    apply MonoidAlgebra.nonUnitalAlgHom_ext' ℤ
    apply FreeSemigroup.hom_ext
    funext i
    have val {α T : Type} [NonUnitalRing T] (y : α → T) (a : α) : ev y (gen a) = y a :=
      DFunLike.congr_fun ((MonoidAlgebra.liftMagma ℤ).symm_apply_apply (FreeSemigroup.lift y))
        (FreeSemigroup.of a)
    change ev x (ev (fun i => gen (j i)) (gen i)) = ev (x ∘ j) (gen i)
    rw [val, val, val, Function.comp_apply]
  exact DFunLike.congr_fun e f

/-- **One identity bounds the nilpotence class of nilpotent subrings.** Every finite associative
ring $A$ has a polynomial identity such that any nilpotent subring of any associative ring
satisfying this single identity has zero products of length $|A|$ or greater. Nilpotence of the
subring means there is some length from which all its products vanish; the new bound is
independent of that length. No multiplicative identity is required.

Source: [A. A. Iskander, *The radical in ring varieties* (§2, Lemma 5)][iskander1977radical]
shows that a degree-raising identity for a product of length $e$ is equivalent to the bound $e$
on nilpotent members. The finite-image estimate proved here supplies $e=|A|$. -/
public theorem exists_identity_bounding_nilpotent_subrings (A : Type) [NonUnitalRing A] [Finite A] :
    ∃ q : RingWord, IsRingIdentity A q ∧ ∀ (C : Type) [NonUnitalRing C], IsRingIdentity C q →
      ∀ H : NonUnitalSubring C,
        (∃ n : ℕ, ∀ (a : H) (l : List H), n ≤ l.length → l.foldl (· * ·) a = 0) →
          ∀ (a : H) (l : List H), Nat.card A ≤ l.length + 1 → l.foldl (· * ·) a = 0 := by
  let k := Nat.card A - 1
  have hk : Nat.card A = k + 1 := by have hp := Nat.card_pos (α := A); dsimp [k]; omega
  obtain ⟨g, hg, hr⟩ := exists_higher_degree_representative _ A (chain k)
    (by rw [chain_length, hk]) (k + 2)
  let orig := MonoidAlgebra.ofMagma ℤ _ (chain k)
  let f := orig - g
  let q := ev (fun i : Fin (k + 1) => gen (i : ℕ)) f
  have spec {R : Type} [NonUnitalRing R] (x : Fin (k + 1) → R) :
      ev x f = FreeSemigroup.lift x (chain k) - ev x g := by
    have he : ev x orig = FreeSemigroup.lift x (chain k) :=
      DFunLike.congr_fun ((MonoidAlgebra.liftMagma ℤ).symm_apply_apply (FreeSemigroup.lift x)) _
    exact (map_sub (ev x) orig g).trans (by rw [he])
  refine ⟨q, fun x => (eval_substitute_gen Fin.val x f).trans ((spec _).trans (sub_eq_zero.mpr
    (hr _).symm)), ?_⟩
  intro C instC hq H ⟨N, hn⟩ a l hl
  apply shorten k g hg _ N hn a l (by omega)
  intro x
  apply sub_eq_zero.mp
  rw [← spec]
  let p := NonUnitalSubringClass.subtype H
  let y (i : ℕ) := if hi : i < k + 1 then p (x ⟨i, hi⟩) else 0
  have hy : y ∘ Fin.val = p ∘ x := funext fun i => by
    simp only [Function.comp_apply, y, dite_eq_left i.isLt]
  apply NonUnitalSubringClass.subtype_injective H
  rw [map_eval, map_zero, ← hy, ← eval_substitute_gen]
  exact hq y

end MathlibExt.Algebra.FiniteRingFiniteBasis
