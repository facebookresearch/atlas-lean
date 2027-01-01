/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.BlockIdempotent
import MathlibExt.GroupTheory.BurnsidePaqb.ScalarCenter
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Characters

/-!
# Kernels in the principal two-block

An even-order element cannot be in every kernel: its column would equal the identity
column and also be orthogonal to it. Scalar action on the whole block consequently
puts every commutator with the given element into a single normal odd-order subgroup.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb

private noncomputable abbrev rep {G : Type} [Group G] (c : Irr G) :
    Representation ℂ G (Irr.repBundle G c).val := (Irr.repBundle G c).val.ρ

/-- **Common kernel of the principal congruence class.** For a finite group $G$ and an ideal $I$
of the complex algebraic integers, intersect the kernels of all irreducible representations in
the central-character congruence class of the trivial representation modulo $I$. For a maximal
ideal over two this is the kernel of the principal two-block.

Source: [T. Breuer, *Blocks of Character Tables* (§3.3-11)][breuerCTBlocks]. -/
@[expose] public noncomputable def principalKernel (G : Type) [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) : Subgroup G :=
  ⨅ c : principalCongruenceClass G I,
    (Representation.asGroupHom ((Irr.repBundle G c.val).val.ρ)).ker

private theorem mem_principalKernel {G : Type} [Group G] [Fintype G]
    {I : Ideal (integralClosure ℤ ℂ)} {x : G} : x ∈ principalKernel G I ↔
      ∀ c ∈ principalCongruenceClass G I, rep c x = 1 := by
  simp only [principalKernel, Subgroup.mem_iInf, Subtype.forall, MonoidHom.mem_ker,
    ← Units.val_inj, Representation.asGroupHom_apply, Units.val_one, rep]

/-- **Normality of the common kernel.** For any finite group $G$ and ideal $I$ of the complex
algebraic integers, the intersection of the kernels of the irreducible representations congruent
to the trivial representation on class sums modulo $I$ is normal in $G$.

Source: [T. Breuer, *Blocks of Character Tables* (§3.3-11)][breuerCTBlocks]. -/
public instance principalKernelNormal {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) : (principalKernel G I).Normal :=
  Subgroup.normal_iInf_normal fun _ ↦ inferInstance

private theorem degree_sq_sum_ne_zero {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) :
    (∑ c ∈ principalCongruenceClass G I, Irr.charFun G c 1 * Irr.charFun G c 1) ≠ 0 := by
  classical
  let B := principalCongruenceClass G I
  let d (c : Irr G) := Module.finrank ℂ (Irr.repBundle G c).val
  have hp : 0 < ∑ c ∈ B, d c * d c := by
    apply Finset.sum_pos'
    · exact fun _ _ ↦ Nat.zero_le _
    · refine ⟨Irr.triv G, trivial_mem_principalCongruenceClass G I, ?_⟩
      have hd1 : (d (Irr.triv G) : ℂ) = 1 :=
        (Irr.charFun_one G _).symm.trans (Irr.charFun_triv G 1)
      have hd : d (Irr.triv G) = 1 := by exact_mod_cast hd1
      simp [hd]
  simpa only [Irr.charFun_one, Nat.cast_sum, Nat.cast_mul, B, d] using
    (Nat.cast_ne_zero.mpr hp.ne' : ((∑ c ∈ B, d c * d c : ℕ) : ℂ) ≠ 0)

/-- **The principal two-block has an odd-order kernel.** If $G$ is finite and $I$ is a maximal
ideal of the complex algebraic integers above two, the intersection of kernels of all ordinary
irreducible representations in the principal two-block has odd order, possibly one.

Source: [T. Breuer, *Blocks of Character Tables* (§3.3-11)][breuerCTBlocks]. -/
public theorem odd_card_principalKernel {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))] :
    Odd (Nat.card (principalKernel G I)) := by
  apply Nat.not_even_iff_odd.mp
  intro he
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := principalKernel G I) 2
    (even_iff_two_dvd.mp he)
  have hx' : Even (orderOf (x : G)) := by rw [Subgroup.orderOf_coe, hx]; decide
  have hz := principal_odd_even_columns I (h := 1) (by simp) hx'
  have heq (c : Irr G) (hc : c ∈ principalCongruenceClass G I) :
      Irr.charFun G c (x : G) = Irr.charFun G c 1 := by
    have hr := mem_principalKernel.mp x.property c hc
    simpa only [Irr.charFun_eq_repBundle_char, Representation.character, map_one] using
      congrArg (LinearMap.trace ℂ (Irr.repBundle G c).val) hr
  exact degree_sq_sum_ne_zero I ((Finset.sum_congr rfl fun c hc ↦ by rw [heq c hc]).symm.trans hz)

private theorem scalar_of_full_norm {G : Type} [Group G] [Finite G] (c : Irr G) (t : G)
    (ht : ‖Irr.charFun G c t‖ = Module.finrank ℂ (Irr.repBundle G c).val) :
    ∃ z : ℂ, rep c t = z • 1 := by
  let enumeration : Fintype G := Fintype.ofFinite G
  let V := (Irr.repBundle G c).val
  have hs : CategoryTheory.Simple V := (Irr.repBundle G c).property
  have hirr : (rep c).IsIrreducible := irreducible_of_simple_fdrep_aux G V (rep c) rfl
  have hV : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (rep c).asModule
  have hpos := Module.finrank_pos (R := ℂ) (M := V)
  have hcard := charpoly_roots_card (rep c) t
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (s := (rep c t).charpoly.roots) (by
    intro he
    rw [he, Multiset.card_zero] at hcard
    exact hpos.ne' hcard.symm)
  have hall := all_roots_eq_of_norm_eq (rep c) t (by
    simpa only [Irr.charFun_eq_repBundle_char] using ht)
  exact ⟨z, eq_smul_one_of_all_roots_eq (rep c) t z fun w hw ↦ hall w hw z hz⟩

/-- **A full-norm character kills commutators with the element.** In a finite group $G$, if an
irreducible complex character $\chi$ has $|\chi(t)|=\chi(1)$, then for every $g\in G$ its
representation sends $gtg^{-1}t^{-1}$ to the identity. No order condition on $t$ is needed.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, equation (15.14), p. 327)][dade1971simple]. -/
public theorem commutator_acts_trivially_of_full_norm {G : Type} [Group G] [Finite G]
    (c : Irr G) (t : G) (hn : ‖Irr.charFun G c t‖ = Module.finrank ℂ (Irr.repBundle G c).val)
    (g : G) : (Irr.repBundle G c).val.ρ (g * t * g⁻¹ * t⁻¹) = 1 := by
  change rep c (g * t * g⁻¹ * t⁻¹) = 1
  obtain ⟨z, hz⟩ := scalar_of_full_norm c t hn
  have hcomm : Commute (rep c g) (rep c t) := by rw [hz]; exact (Commute.one_right _).smul_right z
  simp only [map_mul, hcomm.eq]
  rw [mul_assoc (rep c t), ← map_mul, mul_inv_cancel, map_one, mul_one, ← map_mul,
    mul_inv_cancel, map_one]

/-- **Full character norms put all commutators in one odd normal subgroup.** Let $G$ be finite,
$t\in G$, and $I$ a maximal ideal of the complex algebraic integers over two. If
$|\chi(t)|=\chi(1)$ for every ordinary irreducible character in the principal two-block, then
there is a normal subgroup of odd order containing $gtg^{-1}t^{-1}$ for every $g\in G$. No order
assumption on $t$ is needed for this implication.

Source: [T. Breuer, *Blocks of Character Tables* (§3.3-11, principal kernel)][breuerCTBlocks]. -/
public theorem central_mod_odd_of_full_norm {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    (t : G) (hall : ∀ c ∈ principalCongruenceClass G I,
      ‖Irr.charFun G c t‖ = Module.finrank ℂ (Irr.repBundle G c).val) :
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  refine ⟨principalKernel G I, inferInstance, odd_card_principalKernel I, fun g ↦ ?_⟩
  apply mem_principalKernel.mpr
  intro c hc
  exact commutator_acts_trivially_of_full_norm c t (hall c hc) g

private theorem normal_class_partition {G : Type} [Group G] [Fintype G]
    (N : Subgroup G) [nN : N.Normal] [Fintype N] : ∃ L : Finset (ConjClasses G),
    ∀ f : G → ℂ, (∑ n : N, f n) = ∑ l ∈ L, ∑ x ∈ conjClass (classRep l), f x := by
  classical
  let U := (N : Set G).toFinset
  let L := U.image ConjClasses.mk
  have he {l : ConjClasses G} (hl : l ∈ L) : U.filter (fun x ↦ ConjClasses.mk x = l) =
      conjClass (classRep l) := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    ext x
    rw [Finset.mem_filter, mem_conjClass_iff, ← ConjClasses.mk_eq_mk_iff_isConj, classRep_spec]
    refine ⟨And.right, fun hx ↦ ⟨?_, hx⟩⟩
    obtain ⟨s, hs⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx).symm
    exact Set.mem_toFinset.mpr (hs ▸ nN.conj_mem a (Set.mem_toFinset.mp ha) s)
  refine ⟨L, fun f ↦ ?_⟩
  have hu : (∑ n : N, f n) = ∑ x ∈ U, f x :=
    (Finset.sum_subtype (p := fun x : G ↦ x ∈ N) U (fun _ ↦ Set.mem_toFinset) f).symm
  rw [hu, ← Finset.sum_fiberwise_of_maps_to (t := L) (g := ConjClasses.mk)
    (fun x hx ↦ Finset.mem_image_of_mem _ hx) f]
  exact Finset.sum_congr rfl fun l hl ↦ by rw [he hl]

private theorem mean_ne_zero {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    (N : Subgroup G) [N.Normal] [Fintype N] (hodd : Odd (Nat.card N)) (c : Irr G)
    (hc : c ∈ principalCongruenceClass G I) : ∃ s : ℂ, s ≠ 0 ∧
      ∀ g : G, (∑ n : N, Irr.charFun G c ((n : G) * g)) = s * Irr.charFun G c g := by
  classical
  obtain ⟨L, hL⟩ := normal_class_partition N
  let A (l : ConjClasses G) :=
    ((conjClass (classRep l)).card : ℂ) * Irr.charFun G c (classRep l) / Irr.charFun G c 1
  have hm (g : G) : (∑ n : N, Irr.charFun G c ((n : G) * g)) =
      (∑ l ∈ L, A l) * Irr.charFun G c g := by
    rw [hL (fun x ↦ Irr.charFun G c (x * g)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ sum_charFun_translate c _ g
  refine ⟨_, ?_, hm⟩
  intro hzero
  have hcard : (Nat.card N : ℂ) = ∑ l ∈ L, ((conjClass (classRep l)).card : ℂ) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
      using hL (fun _ ↦ (1 : ℂ))
  have hcon (g : G) := (Finset.mem_filter.mp hc).2 g
  choose a ha he using hcon
  have hmI : (∑ l ∈ L, a (classRep l)) ∈ I := I.sum_mem fun l _ ↦ ha _
  have hval : (∑ l ∈ L, a (classRep l)) = -(Nat.card N : integralClosure ℤ ℂ) := by
    apply Subtype.ext
    change (integralClosure ℤ ℂ).val (∑ l ∈ L, a (classRep l)) =
      (integralClosure ℤ ℂ).val (-(Nat.card N : integralClosure ℤ ℂ))
    rw [map_neg, map_natCast]
    simp only [map_sum, Subalgebra.val_apply, he, Finset.sum_sub_distrib, ← hcard]
    change (∑ l ∈ L, A l) - (Nat.card N : ℂ) = _
    rw [hzero, zero_sub]
  have hmem : (Nat.card N : integralClosure ℤ ℂ) ∈ I := I.neg_mem_iff.mp (hval ▸ hmI)
  have hd : (2 : ℤ) ∣ Nat.card N := Ideal.mem_span_singleton.mp
    ((Ideal.mem_of_liesOver I (Ideal.span ({2} : Set ℤ)) _).mpr (by simpa using hmem))
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by exact_mod_cast hd))

/-- **The kernel test at the degree.** If an ordinary irreducible character $\chi$ of a finite
group satisfies $\chi(x)=\chi(1)$, its representation sends $x$ to the identity. This includes
the trivial character and does not require $x$ to be an involution.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, Proposition 4.38(a))][dade1971simple]. -/
public theorem acts_trivially_of_char_eq_degree {G : Type} [Group G] [Finite G] (c : Irr G)
    (x : G) (hchar : Irr.charFun G c x = Irr.charFun G c 1) : (Irr.repBundle G c).val.ρ x = 1 := by
  have hs' : ‖Irr.charFun G c x‖ = Module.finrank ℂ (Irr.repBundle G c).val := by
    rw [hchar, Irr.charFun_one, Complex.norm_natCast]
  obtain ⟨z, hz⟩ := scalar_of_full_norm c x hs'
  have htr := congrArg (LinearMap.trace ℂ (Irr.repBundle G c).val) hz
  change (rep c).character x = _ at htr
  rw [map_smul, show (1 : Module.End ℂ (Irr.repBundle G c).val) = LinearMap.id from rfl,
    LinearMap.trace_id, smul_eq_mul, ← Irr.charFun_eq_repBundle_char, hchar, Irr.charFun_one] at htr
  have hd : (Module.finrank ℂ (Irr.repBundle G c).val : ℂ) ≠ 0 := by
    let V := (Irr.repBundle G c).val
    have hV : CategoryTheory.Simple V := (Irr.repBundle G c).property
    have hr : (rep c).IsIrreducible := irreducible_of_simple_fdrep_aux G V (rep c) rfl
    have hn : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (rep c).asModule
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have hz1 : z = 1 := mul_right_cancel₀ hd (htr.symm.trans (one_mul _).symm)
  simpa only [hz1, one_smul] using hz

/-- **Maximality of the odd-order principal kernel.** Let $G$ be finite and let $I$ lie above
$(2)$ in the complex algebraic integers. Every normal subgroup of odd order lies in the common
kernel of all irreducible representations congruent to the trivial character on class sums
modulo $I$. Thus for a maximal $I$ this kernel is the largest normal subgroup of odd order.
The trivial normal subgroup is allowed.

Source: [T. Breuer, *Blocks of Character Tables* (§3.3-11)][breuerCTBlocks]. -/
public theorem odd_normal_le_principalKernel {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    (N : Subgroup G) [N.Normal] (hodd : Odd (Nat.card N)) : N ≤ principalKernel G I := by
  classical
  intro x hx
  apply mem_principalKernel.mpr
  intro c hc
  obtain ⟨s, hs, hm⟩ := mean_ne_zero I N hodd c hc
  have hsum := Equiv.sum_comp (Equiv.mulRight (⟨x, hx⟩ : N)) (fun n : N ↦ Irr.charFun G c n)
  have hchar : Irr.charFun G c x = Irr.charFun G c 1 := by
    apply mul_left_cancel₀ hs
    simpa only [← hm, mul_one, Equiv.coe_mulRight, Subgroup.coe_mul] using hsum
  exact acts_trivially_of_char_eq_degree c x hchar

/-- **Local odd normal factors do not change principal character values.** In a finite group $H$,
let $N$ be a normal subgroup of odd order and let $I$ be an ideal over two of the complex
algebraic integers. Every principal character $\psi$ of $H$ satisfies $\psi(nx)=\psi(x)$ for
$n\in N$ and $x\in H$, since $N$ acts trivially. This assertion concerns characters of $H$ itself.

Source: [T. Breuer, *Blocks of Character Tables* (§3.3-11, kernel of a block)][breuerCTBlocks]. -/
public theorem charFun_mul_of_odd_normal {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    (N : Subgroup G) [N.Normal] (ho : Odd (Nat.card N)) {c : Irr G}
    (hc : c ∈ principalCongruenceClass G I) (n : N) (x : G) :
    Irr.charFun G c ((n : G) * x) = Irr.charFun G c x := by
  have h := mem_principalKernel.mp (odd_normal_le_principalKernel I N ho n.property) c hc
  simp only [Irr.charFun_eq_repBundle_char, Representation.character]
  change LinearMap.trace ℂ _ (rep c ((n : G) * x)) = _
  rw [map_mul, h, one_mul]

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
