/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Automorphisms stabilizing a series down to the Frattini subgroup

Fix a `p`-group `Q` of stabilizing automorphisms. In `G ⋊ Q`, the subgroups `S i ⋊ Q` form a
subnormal chain. If `P` is a Sylow subgroup containing `Q`, the bottom term `Φ(G) ⋊ Q` lies in
every conjugate of `P Φ(G)`: its relative index is both a power of `p` and prime to `p`.
For the normal core `T` of `P Φ(G)`, the Frattini argument and the nongenerator property then
make `P ∩ T` normal. Thus all displacements of `Q` lie in a normal `p`-subgroup of `G`.

For a fixed Sylow `p`-subgroup of `G`, the automorphisms in `A` fixing its cosets therefore
contain every Sylow `p`-subgroup of `A`. A nonidentity element of other prime order cannot lie
in this fixer: its displacements would belong to two subgroups of coprime orders. The fixer
is consequently the unique Sylow `p`-subgroup of `A`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.12 (Ya. G.
Berkovich). UnsolvedMath record UM-00700223 (`KOU-4.12`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FrattiniSeriesStabilityGroupKourovka4Problem12Wanted

/-- Kourovka 4.12 (Ya. G. Berkovich): let `A` be a group of automorphisms of a finite group `G`
stabilizing a series `G = G₀ ≥ G₁ ≥ ⋯ ≥ Gₙ = Φ(G)` of normal subgroups ending with the Frattini
subgroup: every `α ∈ A` acts trivially on each factor, `g⁻¹ α(g) ∈ Gᵢ₊₁` for `g ∈ Gᵢ`. Then `A` is
nilpotent. -/
def frattiniSeriesStabilityGroupNilpotent : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A : Subgroup (MulAut G)) (n : ℕ) (S : ℕ → Subgroup G),
    S 0 = ⊤ → S n = frattini G → (∀ i, (S i).Normal) → (∀ i < n, S (i + 1) ≤ S i) →
    (∀ α ∈ A, ∀ i < n, ∀ g ∈ S i, g⁻¹ * α g ∈ S (i + 1)) → Group.IsNilpotent A

open Subgroup SemidirectProduct

private def cosetFixer {G : Type*} [Group G] (A : Subgroup (MulAut G)) (B : Subgroup G) :
    Subgroup A where
  carrier := {a | ∀ g : G, g⁻¹ * (a : MulAut G) g ∈ B}
  one_mem' g := by simp
  mul_mem' {a b} ha hb g := by
    change g⁻¹ * (a : MulAut G) ((b : MulAut G) g) ∈ B
    simpa only [mul_assoc, mul_inv_cancel_left] using B.mul_mem (hb g) (ha ((b : MulAut G) g))
  inv_mem' {a} ha g := by
    change g⁻¹ * (a : MulAut G).symm g ∈ B
    simpa using B.inv_mem (ha ((a : MulAut G).symm g))

private def level {G Q : Type*} [Group G] [Group Q] (f : Q →* MulAut G)
    (S : Subgroup G) (h : ∀ a : Q, ∀ g ∈ S, f a g ∈ S) : Subgroup (G ⋊[f] Q) where
  carrier := {x | x.left ∈ S}
  one_mem' := S.one_mem
  mul_mem' {_ _} hx hy := S.mul_mem hx (h _ _ hy)
  inv_mem' {_} hx := h _ _ (S.inv_mem hx)

private theorem normal_level {G Q : Type*} [Group G] [Group Q] (f : Q →* MulAut G)
    (S T : Subgroup G) [T.Normal] (hs ht) (h : ∀ a : Q, ∀ g ∈ S, g⁻¹ * f a g ∈ T) :
    ((level f T ht).subgroupOf (level f S hs)).Normal := by
  let F : level f S hs →* G ⧸ T :=
    { toFun := fun x => QuotientGroup.mk x.val.left
      map_one' := rfl
      map_mul' := fun x y => by
        change QuotientGroup.mk (x.val.left * f x.val.right y.val.left) = _
        rw [QuotientGroup.mk_mul]
        congr 1
        exact (QuotientGroup.eq.mpr (h _ _ y.property)).symm }
  have he : (level f T ht).subgroupOf (level f S hs) = F.ker := by
    ext x
    exact (QuotientGroup.eq_one_iff x.val.left).symm
  rw [he]
  infer_instance

/-- The cosets of `K` in `K N` are counted by the relative index on `N`, since `N` is normal. -/
private theorem normal_right_index {M : Type*} [Group M] [Finite M] (K N : Subgroup M)
    [N.Normal] : K.relIndex N ∣ K.index := by
  have h₁ := relIndex_mul_card K N
  have h₂ := relIndex_mul_card N K
  rw [inf_comm N K] at h₂
  have h₃ := relIndex_mul_card K (K ⊔ N)
  rw [inf_of_le_left le_sup_left] at h₃
  have h₄ := relIndex_mul_card N (K ⊔ N)
  rw [inf_of_le_left le_sup_right, relIndex_sup_right] at h₄
  have he : K.relIndex N * Nat.card K = Nat.card (K ⊔ N : Subgroup M) := calc
    _ = K.relIndex N * (N.relIndex K * Nat.card (K ⊓ N : Subgroup M)) := by rw [h₂]
    _ = N.relIndex K * (K.relIndex N * Nat.card (K ⊓ N : Subgroup M)) := by ac_rfl
    _ = _ := by rw [h₁, h₄]
  rw [Nat.mul_right_cancel (Nat.card_pos (α := K)) (he.trans h₃.symm)]
  exact relIndex_dvd_index_of_le le_sup_left

/-- Restricting the index to a subnormal subgroup introduces no new prime factor. -/
private theorem index_step {M : Type*} [Group M] [Finite M] (K H J : Subgroup M)
    (hj : J ≤ H) [(J.subgroupOf H).Normal] : K.relIndex J ∣ K.relIndex H := by
  rw [← relIndex_subgroupOf hj]
  change (K.subgroupOf H).relIndex (J.subgroupOf H) ∣ (K.subgroupOf H).index
  exact normal_right_index _ _

private theorem chain_index {M : Type*} [Group M] [Finite M] (K : Subgroup M)
    (n : ℕ) (H : ℕ → Subgroup M) (h0 : H 0 = ⊤)
    (hs : ∀ i < n, H (i + 1) ≤ H i) (hn : ∀ i < n, ((H (i + 1)).subgroupOf (H i)).Normal) :
    K.relIndex (H n) ∣ K.index := by
  have aux (i : ℕ) (hi : i ≤ n) : K.relIndex (H i) ∣ K.index := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      have hlt : i < n := hi
      have := hn i hlt
      exact (index_step K _ _ (hs i hlt)).trans (ih hlt.le)
  exact aux n le_rfl

/-- A normal subgroup sandwiched between a nongenerating normal subgroup and its product
with a Sylow subgroup has a Sylow subgroup normal in the ambient group. -/
private theorem lift_sylow {M : Type*} [Group M] [Finite M] {p : ℕ} [Fact p.Prime]
    (P : Sylow p M) (F T : Subgroup M) [F.Normal] [T.Normal]
    (hf : F ≤ T) (ht : T ≤ P.1 ⊔ F) (nong : ∀ L : Subgroup M, L ⊔ F = ⊤ → L = ⊤) :
    (P.1 ⊓ T).Normal := by
  have hnd : ¬ p ∣ P.1.relIndex T := fun h =>
    P.not_dvd_index (h.trans (normal_right_index P.1 T))
  let R : Sylow p T := (P.isPGroup.comap_subtype (K := T)).toSylow hnd
  have he : R.1.map T.subtype = P.1 ⊓ T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · intro hx
      exact ⟨⟨x, hx.2⟩, hx.1, rfl⟩
  let L : Subgroup M := normalizer ((P.1 ⊓ T : Subgroup M) : Set M)
  have htop : L ⊔ T = ⊤ := by
    dsimp only [L]
    rw [← he]
    exact R.normalizer_sup_eq_top
  apply normalizer_eq_top_iff.mp
  apply nong L
  apply top_unique
  rw [← htop]
  refine sup_le le_sup_left fun t htT => ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup_of_normal_right.mp (ht htT)
  have hxT : x ∈ T := by simpa using T.mul_mem htT (T.inv_mem (hf hy))
  exact (L ⊔ F).mul_mem ((le_sup_left : L ≤ L ⊔ F) (le_normalizer (H := P.1 ⊓ T) ⟨hx, hxT⟩))
    ((le_sup_right : F ≤ L ⊔ F) hy)

private theorem char_mem {G : Type*} [Group G] (a : MulAut G) {g : G} (hg : g ∈ frattini G) :
    a g ∈ frattini G :=
  characteristic_iff_map_le.mp (inferInstance : (frattini G).Characteristic) a ⟨g, hg, rfl⟩

private theorem base_normal {G Q : Type*} [Group G] [Group Q] (f : Q →* MulAut G) :
    ((frattini G).map (inl : G →* G ⋊[f] Q)).Normal := by
  constructor
  rintro _ ⟨g, hg, rfl⟩ x
  refine ⟨x.left * f x.right g * x.left⁻¹,
    Subgroup.Normal.conj_mem _ (char_mem (f x.right) hg) x.left, ?_⟩
  simp only [map_mul, map_inv, inl_aut]
  conv_rhs => rw [← inl_left_mul_inr_right x]
  group

private theorem base_nongenerating {G Q : Type*} [Group G] [Finite G] [Group Q]
    (f : Q →* MulAut G) (L : Subgroup (G ⋊[f] Q))
    (h : L ⊔ (frattini G).map inl = ⊤) : L = ⊤ := by
  have := base_normal f
  have he : L.comap inl = ⊤ := frattini_nongenerating (by
    apply top_unique
    intro g _
    have hm : inl g ∈ L ⊔ (frattini G).map inl := h ▸ mem_top _
    obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, he⟩ := mem_sup_of_normal_right.mp hm
    have hx' : inl (g * y⁻¹) ∈ L := by
      rw [map_mul, map_inv, ← he, mul_inv_cancel_right]
      exact hx
    exact mem_sup_of_normal_right.mpr
      ⟨g * y⁻¹, hx', y, hy, inv_mul_cancel_right g y⟩)
  have hf : (frattini G).map (inl : G →* G ⋊[f] Q) ≤ L := by
    apply map_le_iff_le_comap.mpr
    rw [he]
    exact le_top
  rwa [sup_eq_left.mpr hf] at h

/-- The local calculation: displacements of a `p`-group of automorphisms lie in a normal
`p`-subgroup of the base. -/
private theorem local_displacements {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q]
    {p : ℕ} [hp : Fact p.Prime] (hq : IsPGroup p Q) (f : Q →* MulAut G)
    (n : ℕ) (S : ℕ → Subgroup G) (h0 : S 0 = ⊤) (hend : S n = frattini G)
    (hn : ∀ i, (S i).Normal) (hs : ∀ i < n, S (i + 1) ≤ S i)
    (ha : ∀ a : Q, ∀ i < n, ∀ g ∈ S i, g⁻¹ * f a g ∈ S (i + 1)) :
    ∃ B : Subgroup G, B.Normal ∧ IsPGroup p B ∧ ∀ a : Q, ∀ g, g⁻¹ * f a g ∈ B := by
  classical
  let M := G ⋊[f] Q
  have : Finite M := Finite.of_equiv _ equivProd.symm
  let F : Subgroup M := (frattini G).map inl
  have : F.Normal := base_normal f
  have invS (i : ℕ) (a : Q) (g : G) (hg : g ∈ S (min i n)) : f a g ∈ S (min i n) := by
    by_cases hi : i < n
    · rw [min_eq_left hi.le] at hg ⊢
      simpa using (S i).mul_mem hg (hs i hi (ha a i hi g hg))
    · rw [min_eq_right (Nat.le_of_not_gt hi), hend] at hg ⊢
      exact char_mem _ hg
  let H (i : ℕ) := level f (S (min i n)) (invS i)
  have htop : H 0 = ⊤ := top_unique fun x _ => by change x.left ∈ S (min 0 n); simp [h0]
  have hstep (i : ℕ) (hi : i < n) : H (i + 1) ≤ H i := by
    intro x hx
    change x.left ∈ S (min (i + 1) n) at hx
    change x.left ∈ S (min i n)
    rw [min_eq_left hi.le]
    apply hs i hi
    simpa [min_eq_left (show i + 1 ≤ n from hi)] using hx
  have hnormal (i : ℕ) (hi : i < n) : ((H (i + 1)).subgroupOf (H i)).Normal := by
    apply normal_level
    simpa [min_eq_left hi.le, min_eq_left (show i + 1 ≤ n from hi)] using fun a => ha a i hi
  let j : Q →* M := inr
  let I : G →* M := inl
  obtain ⟨P, hP⟩ := ((hq.to_subgroup ⊤).map j).exists_le_sylow
  have hj (a : Q) : j a ∈ P.1 := hP ⟨a, mem_top _, rfl⟩
  let U : Subgroup M := P.1 ⊔ F
  let T := U.normalCore
  have hF : F ≤ T := by
    intro x hx g
    exact (le_sup_right : F ≤ U) (Subgroup.Normal.conj_mem x hx g)
  have incl (K : Subgroup M) (hK : F ≤ K) (hk : ¬ p ∣ K.index) : H n ≤ K := by
    let ρ : H n →* Q := rightHom.comp (H n).subtype
    have hker : ρ.ker ≤ K.subgroupOf (H n) := by
      intro x hx
      have hr : x.val.right = 1 := hx
      apply hK
      refine ⟨x.val.left, ?_, ?_⟩
      · have hx' := x.property
        change x.val.left ∈ S (min n n) at hx'
        simpa [hend] using hx'
      · change inl (φ := f) x.val.left = x.val
        simpa only [hr, map_one, mul_one] using inl_left_mul_inr_right x.val
    have hdiv : K.relIndex (H n) ∣ Nat.card Q := by
      refine (Subgroup.index_dvd_of_le hker).trans ?_
      rw [Subgroup.index_ker]
      exact card_subgroup_dvd_card _
    obtain ⟨k, he⟩ := hq.exists_card_eq
    obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow hp.out).mp (he ▸ hdiv)
    apply relIndex_eq_one.mp
    rcases l with _ | l
    · simpa using hl
    · exact False.elim (hk ((hl ▸ dvd_pow_self p (Nat.succ_ne_zero l)).trans
        (chain_index K n H htop hstep hnormal)))
  have hHT : H n ≤ T := by
    intro x hx g
    let e := (MulAut.conj g).toMonoidHom
    apply incl (U.comap e) (fun y hy => (le_sup_right : F ≤ U)
      (Subgroup.Normal.conj_mem y hy g)) _ hx
    rw [index_comap_of_surjective _ (MulAut.conj g).surjective]
    exact fun hd => P.not_dvd_index (hd.trans (index_dvd_of_le le_sup_left))
  let D := P.1 ⊓ T
  have : D.Normal := lift_sylow P F T hF U.normalCore_le (base_nongenerating f)
  have hD (a : Q) : j a ∈ D := ⟨hj a, hHT (show (1 : G) ∈ S (min n n) from one_mem _)⟩
  refine ⟨D.comap I, inferInstance, ?_, fun a g => ?_⟩
  · let u : D.comap I →* D := (I.comp (D.comap I).subtype).codRestrict D fun x => x.property
    exact (P.isPGroup.to_le (inf_le_left : D ≤ P.1)).of_injective u fun x y he =>
      Subtype.ext (inl_injective (congrArg Subtype.val he))
  · change I (g⁻¹ * f a g) ∈ D
    rw [map_mul, map_inv, show I (f a g) = j a * I g * (j a)⁻¹ from by
      simpa only [j, I, map_inv] using inl_aut (φ := f) a g]
    have hh := D.mul_mem (Subgroup.Normal.conj_mem _ (hD a) (I g)⁻¹)
      (D.inv_mem (hD a))
    simpa [mul_assoc] using hh

private theorem nilpotent_of_local {G : Type*} [Group G] [Finite G] (A : Subgroup (MulAut G))
    (h : ∀ (p : ℕ) [Fact p.Prime] (Q : Subgroup A), IsPGroup p Q → ∀ P : Sylow p G,
      Q ≤ cosetFixer A P.1) : Group.IsNilpotent A := by
  classical
  apply ((Group.isNilpotent_of_finite_tfae (G := A)).out 1 4).mpr
  intro p hp P
  let B : Sylow p G := Classical.choice inferInstance
  let K := cosetFixer A B.1
  -- Any prime divisor of the fixer other than `p` would give an automorphism whose
  -- displacements belong simultaneously to Sylow subgroups for two different primes.
  have hK : IsPGroup p K := by
    apply (isPGroup_iff_primeFactors_card_subset hp.out.ne_zero).mpr
    intro q hq
    obtain ⟨hq', hd, _⟩ := Nat.mem_primeFactors.mp hq
    suffices he : q = p by
      rw [he]
      exact Nat.mem_primeFactors.mpr ⟨hp.out, dvd_rfl, hp.out.ne_zero⟩
    by_contra hne
    have : Fact q.Prime := ⟨hq'⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q hd
    let C : Sylow q G := Classical.choice inferInstance
    have hz : IsPGroup q (zpowers (x : A)) := IsPGroup.of_card (n := 1) (by
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx, pow_one])
    have hy := h q _ hz C (mem_zpowers (x : A))
    obtain ⟨k, hk⟩ := B.isPGroup.exists_card_eq
    obtain ⟨l, hl⟩ := C.isPGroup.exists_card_eq
    have hdj : Disjoint B.1 C.1 := disjoint_of_coprime_natCard (by
      rw [hk, hl]
      exact ((Nat.coprime_primes hp.out hq').mpr (Ne.symm hne)).pow_left _ |>.pow_right _)
    have he : x = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      apply DFunLike.ext
      intro g
      have hm : g⁻¹ * (x.val.val : MulAut G) g ∈ (⊥ : Subgroup G) :=
        hdj.le_bot ⟨x.property g, hy g⟩
      exact (inv_mul_eq_one.mp hm).symm
    exact hq'.ne_one (hx.symm.trans (by simp [he]))
  have hh (R : Sylow p A) : K = R.1 := R.maximal_isPGroup.eq_of_ge hK (h p _ R.isPGroup B)
  have : Subsingleton (Sylow p A) := ⟨fun R T => Sylow.ext ((hh R).symm.trans (hh T))⟩
  exact Sylow.normal_of_subsingleton P

/--
Resolved true: Schmid proves that a group of automorphisms of a finite group stabilizing a series
from the group down to its Frattini subgroup is nilpotent; the Kourovka Archive answers 4.12 "Yes,
it is". Stated for series of normal subgroups. Source: E. I. Khukhro and V. D. Mazurov (eds.),
Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026),
Archive of Solved Problems, Problem 4.12 (Ya. G. Berkovich); resolution: P. Schmid, Nilpotente
Gruppen und Stabilitätsgruppen, Math. Ann. 202 (1973), 57-69, Kourovka Archive of Solved Problems,
Problem 4.12: Yes, it is, https://doi.org/10.1007/BF01351205.
-/
public theorem frattiniSeriesStabilityGroupNilpotent_holds :
    frattiniSeriesStabilityGroupNilpotent := by
  intro G _ _ A n S h0 hend hn hs ha
  apply nilpotent_of_local A
  intro p _ Q hQ P
  let f := A.subtype.comp Q.subtype
  obtain ⟨N, hN, hpN, hdisp⟩ := local_displacements hQ f n S h0 hend hn hs
    (fun a => ha a.val.val a.val.property)
  exact fun a h g => hpN.le_sylow_of_normal P (hdisp ⟨a, h⟩ g)

end MathlibExt.GroupTheory.FrattiniSeriesStabilityGroupKourovka4Problem12Wanted
