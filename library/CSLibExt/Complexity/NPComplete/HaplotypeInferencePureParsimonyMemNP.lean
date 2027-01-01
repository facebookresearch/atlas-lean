/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HaplotypeInferencePureParsimonyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# HAPLOTYPE INFERENCE BY PURE PARSIMONY belongs to NP

An instance is a number `m` of sites, a list `G` of genotypes and a bound `K`. A certificate is a
list `H` of haplotypes, each written as a list of bits, together with one list of pairs of bits
per genotype, in the order of `G`: at each site of the genotype, the bits that its first and its
second haplotype carry there. The check `check i c` asks that the instance is well formed, that
`H` has at most `K` entries, and that each genotype `g` and its pairs `e` match: `e` has one pair
per site of `g`, each pair fits the symbol of its site (both bits `0` at a `0`, both `1` at a `1`,
two different bits at a `2`), and the first bits of `e`, and also its second bits, form a member
of `H`.

* `check_sound`: a passing certificate gives a well-formed, feasible instance. The haplotypes of
  `H`, read as functions on the `m` sites, form a set of at most `|H| ≤ K` haplotypes, and the
  two members of `H` named by the pairs of a genotype explain it.
* `check_complete`, `length_certificateOf_le`: for a well-formed instance and a set of at most `K`
  haplotypes that explains every genotype, pick two explaining members for each genotype. The
  certificate lists the picked haplotypes, at most two per genotype and all in the set, and the
  pairs of bits of each genotype's two picks. It passes, and it has at most `47 (|x| + 1)` bits on
  an encoding `x` of the instance, since `x` spends at least one bit on each symbol of a genotype.
  When `G` is empty, `m` may be far larger than `|x|`, and the certificate then lists nothing.
* `checkRaw`: the check on raw bit strings, built from the polynomial-time loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`. Nested lockstep loops walk the genotypes and
  their pairs, and then the sites of one genotype and its pairs. A loop over `H` looks for the
  haplotype that the first bits, or the second bits, of a genotype's pairs spell, and a binary
  comparison of the number of frames of `H` with `K` bounds `|H|`. `checkRaw_eq` relates it to
  `check` on decoded inputs.
* `haplotypeInferencePureParsimony_mem_NP`: HAPLOTYPE INFERENCE BY PURE PARSIMONY belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HaplotypeInferencePureParsimony

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: a list of haplotypes, each a list of bits, and for each genotype, in order,
the pairs of bits that its two haplotypes carry at its sites. -/
private abbrev Certificate := List (List Bool) × List (List (Bool × Bool))

/-- The bits `a` and `b` of two haplotypes fit the genotype symbol `v` at one site: both are
`false` when `v = 0`, both are `true` when `v = 1`, and they differ when `v = 2`. -/
private def siteOk (v : ℕ) (a b : Bool) : Bool :=
  (!decide (v = 0) || !a && !b) && (!decide (v = 1) || a && b) && (!decide (v = 2) || a != b)

/-- The bits `h` are one side of the pairs `e`, the side being read by `side`. -/
private def sideOk (side : Bool × Bool → Bool) (e : List (Bool × Bool)) (h : List Bool) : Bool :=
  decide (e.length = h.length) && (e.zip h).all fun p => side p.1 == p.2

/-- The pairs `e` explain the genotype `g` by haplotypes listed in `H`: one pair per site, each
fitting the symbol of its site, and the first bits and the second bits each form a member of
`H`. -/
private def explained (H : List (List Bool)) (g : List ℕ) (e : List (Bool × Bool)) : Bool :=
  (decide (g.length = e.length) && (g.zip e).all fun p => siteOk p.1 p.2.1 p.2.2) &&
    H.any (sideOk Prod.fst e) && H.any (sideOk Prod.snd e)

/-- The check of a certificate `(H, E)` against a decoded instance `(m, G, K)`. -/
private def check : HaplotypeInferencePureParsimonyInstance → Certificate → Bool
  | (m, G, K), (H, E) =>
    G.all (fun g => decide (g.length = m) && g.all fun v => !decide (2 < v)) &&
      !decide (K < H.length) &&
      (decide (G.length = E.length) && (G.zip E).all fun p => explained H p.1 p.2)

private theorem siteOk_iff {v : ℕ} {a b : Bool} :
    siteOk v a b = true ↔
      (v = 0 → a = false ∧ b = false) ∧ (v = 1 → a = true ∧ b = true) ∧ (v = 2 → a ≠ b) := by
  cases a <;> cases b <;> simp [siteOk]

private theorem sideOk_iff {side : Bool × Bool → Bool} {e : List (Bool × Bool)} {h : List Bool} :
    sideOk side e h = true ↔ e.map side = h := by
  have key : e.map side = h ↔ List.Forall₂ (fun p b => side p = b) e h := by
    rw [← List.forall₂_map_left_iff, List.forall₂_eq_eq_eq]
  rw [key, List.forall₂_iff_zip]
  simp [sideOk]

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance: the haplotypes
it lists explain every genotype, and there are at most `K` of them. -/
private theorem check_sound {i : HaplotypeInferencePureParsimonyInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ HaplotypeInferencePureParsimonyFeasible i := by
  obtain ⟨m, gs, K⟩ := i
  obtain ⟨H, E⟩ := c
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨hwf, hK⟩, hlen, hexp⟩ := h
  -- the haplotype that a list of bits spells: the bit at position `k` at site `k`
  let toHap : List Bool → Fin m → Bool := fun l k => l.getD k false
  refine ⟨fun g hg => (hwf g hg), (H.map toHap).toFinset, ?_, fun g hg => ?_⟩
  · exact (List.toFinset_card_le _).trans (by simpa using hK)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have hjE : j < E.length := hlen ▸ hj
  have hmem : (gs[j], E[j]) ∈ gs.zip E :=
    List.mem_iff_getElem.mpr ⟨j, by simp [hj, hjE], by simp⟩
  have hx := hexp _ hmem
  simp only [explained, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true, sideOk_iff] at hx
  obtain ⟨⟨⟨hge, hsite⟩, ⟨h₁, h₁H, rfl⟩⟩, ⟨h₂, h₂H, rfl⟩⟩ := hx
  refine ⟨toHap (E[j].map Prod.fst), List.mem_toFinset.mpr (List.mem_map_of_mem h₁H),
    toHap (E[j].map Prod.snd), List.mem_toFinset.mpr (List.mem_map_of_mem h₂H), fun k => ?_⟩
  have hk : (k : ℕ) < gs[j].length := by rw [(hwf _ hg).1]; exact k.2
  have hkE : (k : ℕ) < E[j].length := hge ▸ hk
  have hs := hsite (gs[j][k], E[j][k])
    (List.mem_iff_getElem.mpr ⟨k, by simp [hk, hkE], by simp⟩)
  rw [siteOk_iff] at hs
  simpa [toHap, List.getD_eq_getElem, hk, hkE] using hs

open Classical in
/-- Two haplotypes of `H` that explain the genotype `g`, when there are such haplotypes. -/
private noncomputable def pick {m : ℕ} (H : Finset (Fin m → Bool)) (g : List ℕ) :
    (Fin m → Bool) × (Fin m → Bool) :=
  if h : ∃ p : (Fin m → Bool) × (Fin m → Bool), p.1 ∈ H ∧ p.2 ∈ H ∧ Explains g p.1 p.2 then
    h.choose
  else (fun _ => false, fun _ => false)

private theorem pick_spec {m : ℕ} {H : Finset (Fin m → Bool)} {g : List ℕ}
    (hg : ∃ h₁ ∈ H, ∃ h₂ ∈ H, Explains g h₁ h₂) :
    (pick H g).1 ∈ H ∧ (pick H g).2 ∈ H ∧ Explains g (pick H g).1 (pick H g).2 := by
  have h : ∃ p : (Fin m → Bool) × (Fin m → Bool), p.1 ∈ H ∧ p.2 ∈ H ∧ Explains g p.1 p.2 := by
    obtain ⟨h₁, h₁H, h₂, h₂H, he⟩ := hg
    exact ⟨(h₁, h₂), h₁H, h₂H, he⟩
  rw [pick, dite_eq_left h]
  exact h.choose_spec

/-- The haplotypes picked for the genotypes `G`. -/
private noncomputable def picked {m : ℕ} (H : Finset (Fin m → Bool)) (G : List (List ℕ)) :
    Finset (Fin m → Bool) :=
  (G.flatMap fun g => [(pick H g).1, (pick H g).2]).toFinset

/-- The pairs of bits that the two haplotypes picked for the genotype `g` carry at each site. -/
private noncomputable def pairsOf {m : ℕ} (H : Finset (Fin m → Bool)) (g : List ℕ) :
    List (Bool × Bool) :=
  List.ofFn fun k => ((pick H g).1 k, (pick H g).2 k)

/-- The certificate of a set `H` of haplotypes for the genotypes `G`: the picked haplotypes as
lists of bits, and for each genotype the pairs of bits of its two picks. -/
private noncomputable def certificateOf {m : ℕ} (H : Finset (Fin m → Bool))
    (G : List (List ℕ)) : Certificate :=
  ((picked H G).toList.map List.ofFn, G.map (pairsOf H))

/-- **Completeness.** A well-formed instance with a set of at most `K` haplotypes that explains
every genotype passes the certificate of that set. -/
private theorem check_complete {i : HaplotypeInferencePureParsimonyInstance} (hw : WellFormed i)
    {H : Finset (Fin i.1 → Bool)} (hK : H.card ≤ i.2.2)
    (hH : ∀ g ∈ i.2.1, ∃ h₁ ∈ H, ∃ h₂ ∈ H, Explains g h₁ h₂) :
    check i (certificateOf H i.2.1) = true := by
  obtain ⟨m, gs, K⟩ := i
  have hsub : picked H gs ⊆ H := by
    intro h hh
    simp only [picked, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hh
    obtain ⟨g, hg, rfl | rfl⟩ := hh
    · exact (pick_spec (hH g hg)).1
    · exact (pick_spec (hH g hg)).2.1
  have hpicked : ∀ g ∈ gs, (pick H g).1 ∈ picked H gs ∧ (pick H g).2 ∈ picked H gs := by
    intro g hg
    simp only [picked, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    exact ⟨⟨g, hg, Or.inl rfl⟩, ⟨g, hg, Or.inr rfl⟩⟩
  simp only [check, certificateOf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.length_map, Finset.length_toList]
  refine ⟨⟨fun g hg => hw g hg, (Finset.card_le_card hsub).trans hK⟩, trivial, fun p hp => ?_⟩
  rw [← List.map_prod_left_eq_zip] at hp
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
  obtain ⟨-, -, hex⟩ := pick_spec (hH g hg)
  have hgm : g.length = m := (hw g hg).1
  simp only [explained, pairsOf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.length_ofFn]
  refine ⟨⟨⟨hgm, fun q hq => ?_⟩, List.any_eq_true.mpr ⟨List.ofFn (pick H g).1, ?_, ?_⟩⟩,
    List.any_eq_true.mpr ⟨List.ofFn (pick H g).2, ?_, ?_⟩⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hjg : j < g.length := by simpa using (Nat.lt_min.mp (by simpa using hj)).1
    have hjm : j < m := hgm ▸ hjg
    rw [List.getElem_zip, List.getElem_ofFn, siteOk_iff]
    have := hex ⟨j, hjm⟩
    simpa [List.getD_eq_getElem, hjg] using this
  · exact List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (hpicked g hg).1, rfl⟩
  · rw [sideOk_iff, List.map_ofFn]
    rfl
  · exact List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (hpicked g hg).2, rfl⟩
  · rw [sideOk_iff, List.map_ofFn]
    rfl

/-! ### The certificate is short -/

/-- If each entry of `L` encodes in `n` bits, framing the entries takes `2 * n + 1` bits per
entry, including the delimiter. -/
theorem length_bitEncode_list_of_eq {α : Type} [BitstringEncoding α] (L : List α)
    (n : ℕ) (h : ∀ a ∈ L, (bitEncode a).length = n) :
    (bitEncode L).length = L.length * (2 * n + 1) := by
  change (((L.map bitEncode).map delimit).flatten).length = _
  rw [List.length_flatten, List.map_map, List.map_map,
    List.map_congr_left (g := fun _ => 2 * n + 1) fun a ha => by simp [h a ha]]
  simp [Nat.mul_comm]

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate
of any set of haplotypes has at most `47 (|x| + 1)` bits. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : HaplotypeInferencePureParsimonyInstance} (hx : bitDecode x = some i) (hw : WellFormed i)
    (H : Finset (Fin i.1 → Bool)) :
    (bitEncode (certificateOf H i.2.1)).length ≤ 47 * (x.length + 1) := by
  obtain ⟨m, gs, K⟩ := i
  -- the genotypes take at least `|G| m` bits of `x`
  obtain ⟨p, rest, rfl, -, hrest⟩ := decoded_pair_parts hx
  obtain ⟨q, r, rfl, hq, -⟩ := decoded_pair_parts hrest
  have hsum := sum_le_of_decode List.length (fun _ _ hb => decoded_list_length_le hb) hq
  rw [List.map_congr_left (g := fun _ => m) fun g hg => (hw g hg).1] at hsum
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hsum
  have hn : gs.length ≤ q.length := decoded_list_length_le hq
  -- the picked haplotypes are at most two per genotype
  have hcard : (picked H gs).card ≤ 2 * gs.length := by
    refine (List.toFinset_card_le _).trans ?_
    simp [List.length_flatMap, List.map_const', Nat.mul_comm]
  have e₁ : (bitEncode ((picked H gs).toList.map List.ofFn)).length =
      (picked H gs).card * (2 * (3 * m) + 1) := by
    rw [length_bitEncode_list_of_eq _ (3 * m) fun l hl => ?_, List.length_map,
      Finset.length_toList]
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hl
    rw [length_bitEncode_bits, List.length_ofFn]
  have e₂ : (bitEncode (gs.map (pairsOf H))).length = gs.length * (2 * (9 * m) + 1) := by
    rw [length_bitEncode_list_of_eq _ (9 * m) fun e he => ?_, List.length_map]
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp he
    rw [length_bitEncode_list_of_eq _ 4 fun _ _ => rfl, pairsOf, List.length_ofFn]
    change m * (2 * 4 + 1) = 9 * m
    ring
  have e₃ : (bitEncode (certificateOf H gs)).length =
      2 * (bitEncode ((picked H gs).toList.map List.ofFn)).length + 1 +
        (bitEncode (gs.map (pairsOf H))).length := by
    change (delimit _ ++ _).length = _
    rw [List.length_append, length_delimit]
    rfl
  rw [e₃, e₁, e₂]
  have hcm := Nat.mul_le_mul_right m hcard
  simp only [List.length_append, length_delimit]
  nlinarith

/-! ### The check on raw bit strings -/

/-- One site, read on `delimit c ++ delimit v ++ p`: the symbol `v` and the pair `p` of haplotype
bits fit. -/
private def siteRaw (_ v p : List Bool) : Bool :=
  siteOk (decodeNat v) ((firstFrame p).headD false) ((afterFrame p).headD false)

/-- One side of a pair `p` of bits, read by `half`, is the bit `b`; read on
`delimit c ++ delimit p ++ b`. -/
private def bitRaw (half : List Bool → List Bool) (_ p b : List Bool) : Bool :=
  (half p).headD false == b.headD false

/-- One side of the pairs `e`, read by `half`, spells the haplotype `h`; read on
`delimit e ++ h`. -/
private def sideRaw (half : List Bool → List Bool) (e h : List Bool) : Bool :=
  all2 (bitRaw half) [] e h

/-- The pairs `e` explain the genotype `g` by haplotypes listed in `H`; read on
`delimit H ++ delimit g ++ e`. -/
private def explRaw (H g e : List Bool) : Bool :=
  all2 siteRaw [] g e && anyF (sideRaw firstFrame) e H && anyF (sideRaw afterFrame) e H

/-- Test whether `g` consists of `decodeNat m` complete frames, each encoding a number at
most `2`. The input to the frame loop's predicate is `delimit m ++ g`. -/
def genoRaw (m g : List Bool) : Bool :=
  frameCountEq m g && allF (fun c v => !decide (decodeNat c < decodeNat v)) [false, true] g

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  let G := firstFrame (afterFrame x)
  let H := firstFrame w
  allF genoRaw (firstFrame x) G && !frameLt (afterFrame (afterFrame x)) H &&
    all2 explRaw H G (afterFrame w)

/-! ### The raw check reads the decoded instance -/

private theorem siteRaw_eq (c : List Bool) {vr pr : List Bool} {v : ℕ} {ab : Bool × Bool}
    (hv : bitDecode vr = some v) (hp : bitDecode pr = some ab) :
    siteRaw c vr pr = siteOk v ab.1 ab.2 := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  rw [siteRaw, bool_eq_of_decode ha, bool_eq_of_decode hb,
    (Option.some.inj hv : decodeNat vr = v)]
  rfl

private theorem sideRaw_eq {half : List Bool → List Bool} {side : Bool × Bool → Bool}
    (hhalf : ∀ {p : List Bool} {ab : Bool × Bool}, bitDecode p = some ab →
      (half p).headD false = side ab)
    {er hr : List Bool} {e : List (Bool × Bool)} {h : List Bool}
    (he : bitDecode er = some e) (hh : bitDecode hr = some h) :
    sideRaw half er hr = sideOk side e h := by
  rw [sideRaw, all2_decode he hh (Q := fun ab b => side ab == b) fun p b ab bit hp hb => by
    rw [bitRaw, hhalf hp, bool_eq_of_decode hb]
    rfl]
  rfl

private theorem explRaw_eq {Hr gr er : List Bool} {H : List (List Bool)} {g : List ℕ}
    {e : List (Bool × Bool)} (hH : bitDecode Hr = some H) (hg : bitDecode gr = some g)
    (he : bitDecode er = some e) : explRaw Hr gr er = explained H g e := by
  have hfst : ∀ {p : List Bool} {ab : Bool × Bool}, bitDecode p = some ab →
      (firstFrame p).headD false = ab.1 := fun hp => by
    rw [bool_eq_of_decode (decode_pair_fields hp).1]
    rfl
  have hsnd : ∀ {p : List Bool} {ab : Bool × Bool}, bitDecode p = some ab →
      (afterFrame p).headD false = ab.2 := fun hp => by
    rw [bool_eq_of_decode (decode_pair_fields hp).2]
    rfl
  rw [explRaw, explained, all2_decode hg he fun _ _ _ _ hv hp => siteRaw_eq [] hv hp,
    anyF_decode hH fun _ _ hh => sideRaw_eq hfst he hh,
    anyF_decode hH fun _ _ hh => sideRaw_eq hsnd he hh]

/-- When `gr` decodes as `g`, `genoRaw mr gr` checks the length against the number encoded
by `mr` and checks that every entry is at most `2`. -/
theorem genoRaw_eq (mr : List Bool) {gr : List Bool} {g : List ℕ}
    (hg : bitDecode gr = some g) :
    genoRaw mr gr = (decide (g.length = decodeNat mr) && g.all fun v => !decide (2 < v)) := by
  rw [genoRaw, frameCountEq_decode hg, allF_decode hg (Q := fun v => !decide (2 < v))
    fun vr v hv => by rw [(Option.some.inj hv : decodeNat vr = v)]; rfl]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : HaplotypeInferencePureParsimonyInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨m, gs, K⟩ := i
  obtain ⟨H, E⟩ := c
  -- the fields: `m`, then the genotypes and `K`; the haplotypes, then the pairs
  have hx₁ := decode_pair_fields hx
  have hx₂ := decode_pair_fields hx₁.2
  have hw₁ := decode_pair_fields hw
  rw [checkRaw, check, allF_decode hx₂.1 fun _ _ hg => genoRaw_eq _ hg, frameLt_decode hw₁.1,
    all2_decode hx₂.1 hw₁.2 fun _ _ _ _ hg he => explRaw_eq hw₁.1 hg he,
    (Option.some.inj hx₁.1 : decodeNat (firstFrame x) = m),
    (Option.some.inj hx₂.2 : decodeNat (afterFrame (afterFrame x)) = K)]

/-! ### The raw check is polynomial-time -/

/-- Checking the number of sites and the alphabet of a genotype, with the site count in
the first frame and the genotype in the suffix, takes polynomial time. -/
theorem polyGenoRaw : IsPolyTime fun s => genoRaw (firstFrame s) (afterFrame s) :=
  combine Bool.and (polyFrameCountEq polyFirstFrame polyAfterFrame)
    (polyAllF (P := fun c v => !decide (decodeNat c < decodeNat v))
      (polyNotB (polyNatLt polyFirstFrame polyAfterFrame)) (polyConst [false, true]) polyAfterFrame)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- a site, read on `delimit c ++ delimit v ++ p`
  have hv := hA.comp hF
  have ha := polyHead ((hA.comp hA).comp hF)
  have hb := polyHead ((hA.comp hA).comp hA)
  have hv₀ : IsPolyTime fun s => decide (decodeNat (firstFrame (afterFrame s)) = 0) :=
    polyNatEq hv (polyConst [])
  have hv₁ : IsPolyTime fun s => decide (decodeNat (firstFrame (afterFrame s)) = 1) :=
    polyNatEq hv (polyConst [true])
  have hv₂ : IsPolyTime fun s => decide (decodeNat (firstFrame (afterFrame s)) = 2) :=
    polyNatEq hv (polyConst [false, true])
  have hSite : IsPolyTime fun s =>
      siteRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and
      (combine Bool.and
        (combine Bool.or (polyNotB hv₀) (combine Bool.and (polyNotB ha) (polyNotB hb)))
        (combine Bool.or (polyNotB hv₁) (combine Bool.and ha hb)))
      (combine Bool.or (polyNotB hv₂) (combine bne ha hb))
  -- one side of a pair against a haplotype bit, read on `delimit c ++ delimit p ++ b`
  have hBit : ∀ {half : List Bool → List Bool}, IsPolyTime half → IsPolyTime fun s =>
      bitRaw half (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    fun hh => combine (· == ·) (polyHead ((hA.comp hF).comp hh)) (polyHead (hA.comp hA))
  have hSide : ∀ {half : List Bool → List Bool}, IsPolyTime half →
      IsPolyTime fun s => sideRaw half (firstFrame s) (afterFrame s) :=
    fun hh => polyAll2 (hBit hh) (polyConst []) hF hA
  -- a genotype and its pairs, read on `delimit H ++ delimit g ++ e`
  have hExpl : IsPolyTime fun s =>
      explRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and
      (combine Bool.and (polyAll2 hSite (polyConst []) (hA.comp hF) (hA.comp hA))
        (polyAnyF (hSide hF) (hA.comp hA) hF))
      (polyAnyF (hSide hA) (hA.comp hA) hF)
  exact combine Bool.and
    (combine Bool.and (polyAllF polyGenoRaw (hX.comp hF) ((hX.comp hA).comp hF))
      (polyNotB (polyFrameLt ((hX.comp hA).comp hA) (hW.comp hF))))
    (polyAll2 hExpl (hW.comp hF) ((hX.comp hA).comp hF) (hW.comp hA))

/-! ### The verifier

The two declarations of this section follow the verifier layer of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. -/

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := HaplotypeInferencePureParsimonyInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable HaplotypeInferencePureParsimonyInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_list
        (polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_bool)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Membership in NP -/

/-- **HAPLOTYPE INFERENCE BY PURE PARSIMONY belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem haplotypeInferencePureParsimony_mem_NP :
    haplotypeInferencePureParsimonyDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 47 * (Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HaplotypeInferencePureParsimonyInstance) x with
  | none => simp [haplotypeInferencePureParsimonyDec, hx, verify]
  | some i =>
    simp only [haplotypeInferencePureParsimonyDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, H, hK, hH⟩
      refine ⟨bitEncode (certificateOf H i.2.1), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw H
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        rw [checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hK hH
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.HaplotypeInferencePureParsimony
