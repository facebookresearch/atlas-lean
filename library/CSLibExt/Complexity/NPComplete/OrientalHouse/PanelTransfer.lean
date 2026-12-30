/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Bridge
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Partition
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Translate

/-!
# Boundary values of a signed crossing

Read each layer on its two rims. Adjacent layers share only ordinary signals there,
so equality of the lists of rim values is enough to join the colorings. The four
outer leads transmit these values, with an inversion after the west cap.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.PanelTransfer

open Tile hiding bands
open Crossing

variable {k : ℕ} {op : Option Logic.Op} {zs : List (ℕ × Option Logic.Op)}

private def neg (cs : List Cable) :=
  (cs.filter fun c => c.src.2 ^^ c.dst.2).map fun c => (c.edge.a, c.edge.b)

private def geometry (k : ℕ) (op : Option Logic.Op) : Prop :=
  let cs := cables k op
  let vs := (darts (layer k op)).map Prod.fst
  (∀ c ∈ cs, (neg cs).contains (c.edge.a, c.edge.b) = (c.src.2 ^^ c.dst.2)) ∧
  (∀ p ∈ (equations k op).map Prod.fst, p ∈ vs ∧ 0 < p.2 ∧ p.2 < 32) ∧
  (∀ t ∈ neg cs, 0 < t.1.2 ∧ t.1.2 < 32) ∧
  (∀ p ∈ vs, 12 ≤ p.1 ∧ p.1 ≤ 108 ∧ 0 ≤ p.2 ∧ p.2 ≤ 32 ∧
    (p.2 = 32 → p ∈ pins (width k op) 32)) ∧
  ∀ p ∈ pins k 0 ++ pins (width k op) 32, p ∈ vs

set_option synthInstance.maxSize 512 in
private theorem layout (h : legal k op) : geometry k op := by
  rcases op with _ | ⟨j⟩ | ⟨j⟩
  · have test : ∀ a : Fin 6, legal a.val none → geometry a.val none := by
      dsimp only [geometry]; decide +kernel
    exact test ⟨k, by simp [legal] at h; omega⟩ h
  · have test : ∀ a : Fin 5, ∀ b : Fin 4, legal a.val (some (.dup b.val)) →
        geometry a.val (some (.dup b.val)) := by dsimp only [geometry]; decide +kernel
    have h' := h
    simp [legal] at h'
    exact test ⟨k, by omega⟩ ⟨j, by omega⟩ h
  · have test : ∀ a : Fin 6, ∀ b : Fin 4, legal a.val (some (.nand b.val)) →
        geometry a.val (some (.nand b.val)) := by dsimp only [geometry]; decide +kernel
    have h' := h
    simp [legal] at h'
    exact test ⟨k, by omega⟩ ⟨j, by omega⟩ h

private theorem vertex {rs : List Tile.Run} {p : Point} :
    p ∈ (darts rs).map Prod.fst ↔ Live rs p := by
  simp [List.mem_map, Live]

private def bits (a : Coloring) (ps : List Point) := ps.map fun p => a p p

private theorem neighbors (h : legal k op) (p : Point) :
    ∃ ds : List Point, ds.Nodup ∧ (∀ q, q ∈ ds ↔ (p, q) ∈ darts (layer k op)) ∧
      ∀ a, readings (cables k op) a p = ds.map (a p) := by
  let es := ((cables k op).flatMap Cable.ends).filter fun t => t.1 == p
  have nd : (es.map key).Nodup := (incidences h).1.sublist (List.filter_sublist.map key)
  have eq : ((cables k op).flatMap Cable.ends).map key = darts (layer k op) := by
    rw [← underlying, darts, List.flatMap_map, List.map_flatMap]
    rfl
  refine ⟨es.map (fun t => t.2.1), ?_, ?_, fun a => by rw [List.map_map]; rfl⟩
  · apply (List.Nodup.of_map key nd).map_on
    intro x hx y hy e
    apply (List.nodup_map_iff_inj_on (List.Nodup.of_map key nd)).mp nd _ hx _ hy
    exact Prod.ext ((beq_iff_eq.mp (List.mem_filter.mp hx).2).trans
      (beq_iff_eq.mp (List.mem_filter.mp hy).2).symm) e
  intro q
  rw [← eq]
  simp [es, key, List.mem_map, and_assoc]

private theorem layer_iff (h : legal k op) (g : Point → Bool) (f : Tile.Run → Bool)
    (gate : ∀ p, Live (layer k op) p → g p = ((equations k op).map Prod.fst).contains p)
    (sign : ∀ c ∈ cables k op, f c.edge = (c.src.2 ^^ c.dst.2)) (u v : List Bool) :
    Physical k op u v ↔ ∃ a, Colored (layer k op) g f a ∧
      u = bits a (pins k 0) ∧ v = bits a (pins (width k op) 32) := by
  classical
  have port (c) (hc : c ∈ cables k op) (x : Bool) :
      ((c.pin x).1, (c.pin (!x)).1) ∈ darts (layer k op) := by
    apply dart_iff.mpr
    refine ⟨c.edge, underlying k op ▸ List.mem_map_of_mem hc, ?_⟩
    cases x
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  have one (a : Coloring) (p : Point) : (readings (cables k op) a p).count true = 1 ↔
      ∃! q, (p, q) ∈ darts (layer k op) ∧ a p q = true := by
    obtain ⟨ds, nd, mem, read⟩ := neighbors h p
    rw [read, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (nd.filter _), Finset.card_eq_one_iff_existsUnique]
    simp only [List.mem_toFinset, List.mem_filter, mem, Function.comp_apply, beq_iff_eq]
  have rim (a b : Coloring) (n : ℕ) (y : ℤ)
      (live : ∀ p ∈ pins n y, Live (layer k op) p) (edge : y = 0 ∨ y = 32)
      (read : ∀ p q, (p, q) ∈ darts (layer k op) → g p = false → a p q = b p p) :
      rimBits (cables k op) a n y = bits b (pins n y) := by
    rw [rimBits, bits, pins, List.map_map]
    apply List.map_congr_left
    intro i hi
    have hp := live (lane i, y) (List.mem_map_of_mem hi)
    have off : g (lane i, y) = false := by
      rw [gate _ hp, Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
      intro e
      have lt := ((layout h).2.1 _ e).2
      dsimp at lt
      omega
    obtain ⟨ds, -, mem, val⟩ := neighbors h (lane i, y)
    rw [val]
    obtain ⟨q, hq⟩ := hp
    have hq' := (mem _).mpr hq
    cases ds with
    | nil => contradiction
    | cons d ds => exact read _ _ ((mem d).mp (.head _)) off
  have top (p) (hp : p ∈ pins k 0) := vertex.mp ((layout h).2.2.2.2 _ (List.mem_append_left _ hp))
  have bot (p) (hp : p ∈ pins (width k op) 32) :=
    vertex.mp ((layout h).2.2.2.2 _ (List.mem_append_right _ hp))
  constructor
  · rintro ⟨a, ha, rfl, rfl, tests⟩
    let b (p q : Point) := if g p then a p q else
      decide (∃ z, (p, z) ∈ darts (layer k op) ∧ a p z = true)
    have pick (p q) (hd : (p, q) ∈ darts (layer k op)) : ∃ c ∈ cables k op,
        ∃ x, p = (c.pin x).1 ∧ q = (c.pin (!x)).1 := by
      obtain ⟨r, hr, e⟩ := dart_iff.mp hd
      rw [← underlying] at hr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
      exact ⟨c, hc, e.elim (fun t => ⟨false, t⟩) (fun t => ⟨true, t⟩)⟩
    have same (p q) (hd : (p, q) ∈ darts (layer k op)) : a p q = b p q := by
      unfold b
      split
      · rfl
      next off =>
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        refine ⟨fun t => ⟨q, hd, t⟩, ?_⟩
        rintro ⟨z, hz, on⟩
        obtain ⟨c, hc, x, rfl, rfl⟩ := pick p q hd
        obtain ⟨d, hd', y, eq, rfl⟩ := pick _ _ hz
        rw [gate _ ⟨_, hd⟩, List.contains_iff_mem] at off
        rw [eq] at on
        exact (ha.2 c hc d hd' x y eq off).trans on
    have diag (p q) (hd : (p, q) ∈ darts (layer k op)) (off : g p = false) : a p q = b p p := by
      rw [same p q hd]; simp [b, off]
    refine ⟨b, ⟨?_, ?_, ?_⟩, rim _ _ _ _ top (.inl rfl) diag, rim _ _ _ _ bot (.inr rfl) diag⟩
    · intro r hr
      rw [← underlying] at hr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
      rw [sign c hc, ← same c.edge.b c.edge.a (port c hc true),
        ← same c.edge.a c.edge.b (port c hc false)]
      exact ha.1 c hc
    · intro p q _ off; simp [b, off]
    intro p q hd hg
    have mem := List.contains_iff_mem.mp ((gate p ⟨q, hd⟩).symm.trans hg)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    simpa only [b, hg, ite_true] using (one a _).mp (tests e he)
  rintro ⟨a, ha, rfl, rfl⟩
  refine ⟨a, ⟨?_, ?_⟩, (rim _ _ _ _ top (.inl rfl) ha.signal).symm,
    (rim _ _ _ _ bot (.inr rfl) ha.signal).symm, ?_⟩
  · intro c hc
    have eq := ha.along c.edge (by rw [← underlying]; exact List.mem_map_of_mem hc)
    rw [sign c hc] at eq
    exact eq
  · intro c hc d hd x y e off
    have hg : g (c.pin x).1 = false := by
      rw [gate _ ⟨_, port c hc x⟩, Bool.eq_false_iff, ne_eq, List.contains_iff_mem]; exact off
    rw [Cable.read, Cable.read, ha.signal _ _ (port c hc x) hg,
      ha.signal _ _ (port d hd y) (e ▸ hg), e]
  intro e he
  have mem := List.mem_map_of_mem (f := Prod.fst) he
  obtain ⟨q, hd⟩ := vertex.mp ((layout h).2.1 _ mem).1
  exact (one a _).mpr (ha.test _ _ hd ((gate _ ⟨q, hd⟩).trans (List.contains_iff_mem.mpr mem)))

private def down : Point := (0, 32)

private def pull (d : Point) (a : Coloring) : Coloring := fun p q => a (d + p) (d + q)

private theorem lift_color (d : Point) (a : Coloring) : ∃ b, pull d b = a := by
  refine ⟨fun p q => a (p - d) (q - d), ?_⟩
  funext p q; simp [pull]

private theorem move {rs : List Tile.Run} {g g' : Point → Bool} {f f' : Tile.Run → Bool}
    (d : Point) (gate : ∀ p, Live rs p → g (d + p) = g' p)
    (sign : ∀ r ∈ rs, f (r.shift d) = f' r) (a : Coloring) :
    Colored (rs.map (Tile.Run.shift d)) g f a ↔ Colored rs g' f' (pull d a) := by
  rw [translate]
  exact ⟨fun h => h.change (fun p hp => (gate p hp).symm) (fun r hr => (sign r hr).symm)
    (fun _ _ => ⟨rfl, fun _ _ => rfl⟩),
    fun h => h.change gate sign (fun _ _ => ⟨rfl, fun _ _ => rfl⟩)⟩

private theorem shifted {p : Point} {rs : List Tile.Run} :
    Live (rs.map (Tile.Run.shift down)) p ↔ ∃ q, Live rs q ∧ down + q = p := by
  constructor
  · intro hp
    obtain ⟨r, hr, e⟩ := live_iff.mp hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    rcases e with rfl | rfl
    · exact ⟨_, live_iff.mpr ⟨s, hs, .inl rfl⟩, rfl⟩
    · exact ⟨_, live_iff.mpr ⟨s, hs, .inr rfl⟩, rfl⟩
  rintro ⟨q, ⟨z, h⟩, rfl⟩
  exact ⟨_, (dart_shift down q z).mpr h⟩

private theorem bounds (valid : ∀ z ∈ zs, legal z.1 z.2 = true) :
    (∀ p ∈ Plan.gates zs, 0 < p.2) ∧ (∀ t ∈ Plan.negatives zs, 0 < t.1.2) ∧
    ∀ p, Live (bands zs) p → 12 ≤ p.1 ∧ p.1 ≤ 108 ∧ 0 ≤ p.2 ∧ p.2 ≤ 32 * (zs.length : ℤ) := by
  induction zs with
  | nil => simp [Plan.gates, Plan.negatives, bands, Live, darts]
  | cons z zs ih =>
    obtain ⟨k, op⟩ := z
    rw [List.forall_mem_cons] at valid
    obtain ⟨-, gates, inv, ends, -⟩ := layout valid.1
    obtain ⟨g, f, vs⟩ := ih valid.2
    rw [Plan.gates, Plan.negatives, List.forall_mem_append, List.forall_mem_append]
    refine ⟨⟨fun p hp => (gates p hp).2.1, List.forall_mem_map.mpr fun p hp => ?_⟩,
      ⟨fun t ht => (inv t ht).1, List.forall_mem_map.mpr fun t ht => ?_⟩, ?_⟩
    · have := g p hp; simp only [Prod.snd_add]; omega
    · have := f t ht; simp only [Prod.snd_add]; omega
    intro p hp
    rw [bands] at hp
    have side : Live (layer k op) p ∨ Live ((bands zs).map (Tile.Run.shift down)) p := by
      simpa only [Live, darts, List.flatMap_append, List.mem_append, exists_or, down] using hp
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases side with a | b
    · obtain ⟨x, y, u, v, -⟩ := ends p (vertex.mpr a)
      exact ⟨x, y, u, by omega⟩
    obtain ⟨q, hq, rfl⟩ := shifted.mp b
    have := vs q hq
    simp only [down, Prod.fst_add, Prod.snd_add]; omega

private def marked (zs : List (ℕ × Option Logic.Op)) (p : Point) := (Plan.gates zs).contains p

private def flipped (zs : List (ℕ × Option Logic.Op)) (r : Tile.Run) :=
  (Plan.negatives zs).contains (r.a, r.b)

private theorem read_down (a : Coloring) (n : ℕ) (y : ℤ) :
    bits a (pins n (32 + y)) = bits (pull down a) (pins n y) := by
  simp [bits, pins, pull, down, Function.comp_def]

private theorem stack (valid : ∀ z ∈ zs, legal z.1 z.2 = true)
    (chain : zs.IsChain (fun z t => width z.1 z.2 = t.1)) {m n : ℕ}
    (first : zs.head?.map Prod.fst = some m)
    (last : zs.getLast?.map (fun z => width z.1 z.2) = some n) :
    (∀ p ∈ pins n (32 * (zs.length : ℤ)), Live (bands zs) p) ∧
    ∀ u v, Stack zs u v ↔ ∃ a, Colored (bands zs) (marked zs) (flipped zs) a ∧
      u = bits a (pins m 0) ∧ v = bits a (pins n (32 * (zs.length : ℤ))) := by
  induction zs generalizing m with
  | nil => simp at first
  | cons z zs ih =>
    obtain ⟨k, op⟩ := z
    obtain rfl : k = m := Option.some.inj first
    rw [List.forall_mem_cons] at valid
    have ok : legal k op := valid.1
    obtain ⟨inv, gates, flips, lim, rim⟩ := layout ok
    obtain ⟨gpos, fpos, box⟩ := bounds valid.2
    let g := marked ((k, op) :: zs)
    let f := flipped ((k, op) :: zs)
    have gate (p) (hp : Live (layer k op) p) :
        g p = ((equations k op).map Prod.fst).contains p := by
      have le := (lim _ (vertex.mpr hp)).2.2.2.1
      rw [Bool.eq_iff_iff, List.contains_iff_mem]
      change (Plan.gates ((k, op) :: zs)).contains p = true ↔ _
      rw [List.contains_iff_mem, Plan.gates, List.mem_append, or_iff_left]
      intro h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      have := gpos _ hq
      simp only [Prod.snd_add] at le; omega
    have sign (c) (hc : c ∈ cables k op) : f c.edge = (c.src.2 ^^ c.dst.2) := by
      have ha : Live (layer k op) c.edge.a := live_iff.mpr
        ⟨c.edge, by rw [← underlying]; exact List.mem_map_of_mem hc, .inl rfl⟩
      have le := (lim _ (vertex.mpr ha)).2.2.2.1
      rw [← inv c hc, neg, Bool.eq_iff_iff]
      change (Plan.negatives ((k, op) :: zs)).contains _ = true ↔ _
      rw [List.contains_iff_mem, List.contains_iff_mem, Plan.negatives, List.mem_append,
        or_iff_left]
      intro h
      obtain ⟨t, ht, e⟩ := List.mem_map.mp h
      rw [← (Prod.mk.inj e).1, Prod.snd_add] at le
      have := fpos _ ht; omega
    have front := layer_iff ok g f gate sign
    have ht : 32 * (((k, op) :: zs).length : ℤ) = 32 + 32 * (zs.length : ℤ) := by
      simp; omega
    rw [bands, ht]
    cases tail : zs with
    | nil =>
      subst zs
      obtain rfl : width k op = n := Option.some.inj last
      simp only [bands, List.map_nil, List.append_nil, List.length_nil, Nat.cast_zero, mul_zero,
        add_zero, Stack, exists_eq_right]
      exact ⟨fun p hp => vertex.mp (rim _ (List.mem_append_right _ hp)), front⟩
    | cons t ts =>
      have head : zs.head?.map Prod.fst = some (width k op) := by
        rw [tail] at chain ⊢; exact congrArg some (List.isChain_cons_cons.mp chain).1.symm
      have rest : zs.getLast?.map (fun z => width z.1 z.2) = some n := by
        rw [tail, List.getLast?_cons_cons] at last; rwa [tail]
      obtain ⟨base, back⟩ := ih valid.2 (by rw [tail] at chain ⊢; exact
        (List.isChain_cons_cons.mp chain).2) head rest
      rw [← tail]
      let ss := (bands zs).map (Tile.Run.shift down)
      have bot (p) (hp : p ∈ pins n (32 + 32 * (zs.length : ℤ))) : Live ss p := by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
        exact shifted.mpr ⟨_, base (lane i, _) (List.mem_map_of_mem hi), by simp [down]⟩
      have right (a : Coloring) : Colored ss g f a ↔
          Colored (bands zs) (marked zs) (flipped zs) (pull down a) := by
        apply move
        · intro p hp
          have pos := (box p hp).2.2.1
          have ng : down + p ∉ (equations k op).map Prod.fst := by
            intro h; have := (gates _ h).2.2
            simp only [down, Prod.snd_add] at this; omega
          rw [Bool.eq_iff_iff]
          simp only [g, marked, Plan.gates, List.contains_iff_mem, List.mem_append]
          rw [or_iff_right ng]
          simp [down]
        intro r hr
        have pos := (box _ (live_iff.mpr ⟨r, hr, .inl rfl⟩)).2.2.1
        have nf : (down + r.a, down + r.b) ∉ neg (cables k op) := by
          intro h; have := (flips _ h).2
          simp only [down, Prod.snd_add] at this; omega
        rw [Bool.eq_iff_iff]
        simp only [f, flipped, Plan.negatives, List.contains_iff_mem, List.mem_append,
          Tile.Run.shift]
        unfold neg at nf
        rw [or_iff_right nf]
        simp [down]
      have seam (p) (hl : Live (layer k op) p) (hr : Live ss p) :
          g p = false ∧ p ∈ pins (width k op) 32 := by
        obtain ⟨q, hq, rfl⟩ := shifted.mp hr
        have pos := (box q hq).2.2.1
        obtain ⟨-, -, -, le, e⟩ := lim _ (vertex.mpr hl)
        have eq : (down + q).2 = 32 := by simp only [down, Prod.snd_add] at le ⊢; omega
        refine ⟨?_, e eq⟩
        rw [gate _ hl, Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
        intro h; exact (ne_of_lt (gates _ h).2.2) eq
      refine ⟨fun p hp => vertex.mp (by
        simp only [darts, List.flatMap_append, List.map_append, List.mem_append]
        exact .inr (vertex.mpr (bot _ hp))), ?_⟩
      intro u v
      rw [Stack]
      constructor
      · rintro ⟨t, ht, hb⟩
        obtain ⟨a, ha, hu, eq⟩ := (front u t).mp ht
        obtain ⟨b, hb, eq', hv⟩ := (back t v).mp hb
        obtain ⟨c, rfl⟩ := lift_color down b
        have join : bits a (pins (width k op) 32) = bits c (pins (width k op) 32) := by
          simpa using eq.symm.trans (eq'.trans (read_down c _ 0).symm)
        obtain ⟨d, hd, l, r⟩ := combine ha ((right c).mpr hb) fun p hl hr =>
          ⟨(seam p hl hr).1, List.map_inj_left.mp join p (seam p hl hr).2⟩
        refine ⟨d, hd, hu.trans (List.map_inj_left.mpr fun p hp => ?_), ?_⟩
        · exact (l p (vertex.mp (rim _ (List.mem_append_left _ hp)))).1.symm
        exact hv.trans ((read_down c _ _).symm.trans (List.map_inj_left.mpr fun p hp =>
          (r p (bot _ hp)).1.symm))
      rintro ⟨a, ha, hu, hv⟩
      obtain ⟨hl, hr⟩ := (colored_append (fun p x y => (seam p x y).1)).mp ha
      refine ⟨_, (front u _).mpr ⟨a, hl, hu, rfl⟩, (back _ _).mpr
        ⟨_, (right a).mp hr, ?_, hv.trans (read_down a _ _)⟩⟩
      exact read_down a _ 0

private def cap (l : Location) (p : Point) :=
  (l.west && p == (0, 544)) || (l.east && p == (127, 544))

private def tap (l : Location) (c : Coloring) (p : Point) :=
  if cap l p then c p (if p.1 = 0 then (4, 544) else (120, 544)) else c p p

private def boundary (l : Location) (c : Coloring) (w a e b : Bool) :=
  tap l c (if l.west then (4, 544) else (0, 544)) = w ∧ tap l c (64, 0) = a ∧
  tap l c (127, 544) = e ∧ tap l c (64, 1087) = b

private theorem lead_flags (l : Location) :
    (∀ p, Live leads p → l.gate p = cap l p) ∧
    ∀ r ∈ leads, l.invert r = (l.west && r.a == (0, 544)) := by
  have clear : ∀ m : Option Bool, ∀ r ∈ leads,
      (Plan.gates (layers m)).contains (r.a - (0, 32)) = false ∧
      (Plan.gates (layers m)).contains (r.b - (0, 32)) = false ∧
      (Plan.negatives (layers m)).contains (r.a - (0, 32), r.b - (0, 32)) = false := by
    decide +kernel
  constructor
  · intro p hp
    obtain ⟨r, hr, rfl | rfl⟩ := live_iff.mp hp <;>
      simp only [Location.gate, cap, (clear l.mask r hr).1, (clear l.mask r hr).2.1, Bool.or_false]
  intro r hr
  simp only [Location.invert, (clear l.mask r hr).2.2, Bool.or_false]

private theorem cap_end (l : Location) {p q : Point} (hd : (p, q) ∈ darts leads)
    (hg : cap l p) : q = if p.1 = 0 then (4, 544) else (120, 544) := by
  have ends : ∀ d ∈ darts leads, (d.1 = (0, 544) → d.2 = (4, 544)) ∧
      (d.1 = (127, 544) → d.2 = (120, 544)) := by decide +kernel
  simp only [cap, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
  rcases hg with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact (ends _ hd).1 rfl
  · exact (ends _ hd).2 rfl

private theorem read_leads (l : Location) (c : Coloring) (h : Colored leads l.gate l.invert c)
    {w a e b : Bool} (pins : boundary l c w a e b) :
    (l.west → w = false) ∧ (l.east → e = true) ∧
    c (12, 32) (12, 32) = w ∧ c (36, 32) (36, 32) = a ∧
    c (12, 1056) (12, 1056) = b ∧ c (36, 1056) (36, 1056) = e := by
  let x := tap l c
  have read (p q) (hd : (p, q) ∈ darts leads) : c p q = x p := by
    unfold x tap
    split
    · next hg => rw [cap_end l hd hg]
    next hg => exact h.signal _ _ hd (((lead_flags l).1 p ⟨q, hd⟩).trans (Bool.eq_false_iff.mpr hg))
  have on (p q) (hd : (p, q) ∈ darts leads) (hg : cap l p) : x p = true := by
    obtain ⟨z, ⟨hz, t⟩, -⟩ := h.test _ _ hd (((lead_flags l).1 p ⟨q, hd⟩).trans hg)
    exact (read p z hz).symm.trans t
  have wire : ∀ r ∈ leads, x r.b = (x r.a ^^ (if r.a = (0, 544) then l.west else false)) := by
    intro r hr
    rw [← read r.b r.a (dart_iff.mpr ⟨r, hr, .inr ⟨rfl, rfl⟩⟩),
      ← read r.a r.b (dart_iff.mpr ⟨r, hr, .inl ⟨rfl, rfl⟩⟩), h.along r hr, (lead_flags l).2 r hr]
    congr 1
    rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq]
    split <;> simp_all
  simp +decide only [leads, runs, List.cons_append, List.nil_append, List.forall_mem_cons,
    ↓reduceIte, Bool.xor_false] at wire
  obtain ⟨hw, ha, he, hb⟩ := pins
  change x (if l.west then (4, 544) else (0, 544)) = w at hw
  have west : (l.west → w = false) ∧ x (4, 544) = w := by
    cases flag : l.west
    · rw [flag] at hw wire
      exact ⟨by simp, (wire.1.trans (Bool.xor_false _)).trans hw⟩
    · rw [flag] at hw wire
      have yes := on (0, 544) (4, 544) (by decide +kernel) (by simp [cap, flag])
      change x (4, 544) = w at hw
      exact ⟨fun _ => by rw [← hw, wire.1, yes]; rfl, hw⟩
  refine ⟨west.1, fun east => he.symm.trans (on (127, 544) (120, 544) (by decide +kernel)
    (by simp [cap, east])), ?_⟩
  suffices x (12, 32) = w ∧ x (36, 32) = a ∧ x (12, 1056) = b ∧ x (36, 1056) = e by
    simpa [x, tap, cap] using this
  change x (64, 0) = a at ha
  change x (127, 544) = e at he
  change x (64, 1087) = b at hb
  obtain ⟨-, w₁, w₂, w₃, a₁, a₂, a₃, b₁, b₂, b₃, e₁, e₂, e₃, e₄, -⟩ := wire
  rw [w₃, w₂, w₁, west.2, a₃, a₂, a₁, ha, ← b₁, ← b₂, ← b₃, hb,
    ← e₁, ← e₂, ← e₃, ← e₄, he]
  exact ⟨rfl, rfl, rfl, rfl⟩

private def paint (west w a e b : Bool) (p : Point) : Bool :=
  if p = (0, 544) then w ^^ west
  else if p ∈ [(4, 544), (4, 4), (12, 4), (12, 32)] then w
  else if p ∈ [(64, 0), (64, 8), (36, 8), (36, 32)] then a
  else if p ∈ [(12, 1056), (12, 1080), (64, 1080), (64, 1087)] then b else e

private theorem write_leads (l : Location) (w a e b : Bool) (west : l.west → w = false)
    (east : l.east → e = true) :
    let c : Coloring := fun p _ => paint l.west w a e b p
    Colored leads l.gate l.invert c ∧ boundary l c w a e b := by
  intro c
  have along : ∀ z w a e b : Bool, ∀ r ∈ leads,
      paint z w a e b r.b = (paint z w a e b r.a ^^ (z && r.a == (0, 544))) := by decide +kernel
  refine ⟨⟨?_, fun _ _ _ _ => rfl, ?_⟩, ?_⟩
  · intro r hr
    rw [(lead_flags l).2 r hr]; exact along _ _ _ _ _ _ hr
  · intro p q hd hg
    rw [(lead_flags l).1 p ⟨q, hd⟩] at hg
    refine ⟨q, ⟨hd, ?_⟩, fun z hz => (cap_end l hz.1 hg).trans (cap_end l hd hg).symm⟩
    simp only [cap, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
    rcases hg with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · change (w ^^ l.west) = true; rw [west h, h]; rfl
    · exact east h
  cases h : l.west <;> simp [boundary, tap, c, paint, h]

private theorem panel_iff (l : Location) (w a e b : Bool) :
    (∃ c, Colored (panel l.mask) l.gate l.invert c ∧ boundary l c w a e b) ↔
      (l.west → w = false) ∧ (l.east → e = true) ∧ Stack (layers l.mask) [w, a] [b, e] := by
  obtain ⟨len, first, last, ok, chain⟩ := layers_ok l.mask
  have body := (stack ok chain first last).2 [w, a] [b, e]
  have box := (bounds ok).2.2
  rw [len] at body box
  let zs := layers l.mask
  let ss := (bands zs).map (Tile.Run.shift down)
  have right (c : Coloring) : Colored ss l.gate l.invert c ↔
      Colored (bands zs) (marked zs) (flipped zs) (pull down c) := by
    apply move
    · intro p hp
      obtain ⟨x, y, -⟩ := box p hp
      have no : cap l (down + p) = false := by
        simp only [Bool.eq_false_iff, ne_eq, cap, Bool.or_eq_true, Bool.and_eq_true,
          beq_iff_eq, down, Prod.ext_iff, Prod.fst_add]; omega
      change (cap l (down + p) || (Plan.gates zs).contains (down + p - down)) = marked zs p
      rw [no, Bool.false_or, add_sub_cancel_left]; rfl
    intro r hr
    have x := (box _ (live_iff.mpr ⟨r, hr, .inl rfl⟩)).1
    have off : (down + r.a == ((0, 544) : Point)) = false := by
      simp [Bool.eq_false_iff, down, Prod.ext_iff]; omega
    simp only [Location.invert, Tile.Run.shift, off, Bool.and_false, Bool.false_or,
      show ((0, 32) : Point) = down from rfl, add_sub_cancel_left, flipped, zs]
  have seam (p) (hl : Live leads p) (hr : Live ss p) :
      l.gate p = false ∧ p ∈ [(12, 32), (36, 32), (12, 1056), (36, 1056)] := by
    have check : ∀ p ∈ (darts leads).map Prod.fst, 12 ≤ p.1 → p.1 ≤ 108 →
        32 ≤ p.2 → p.2 ≤ 1056 → p ∈ [(12, 32), (36, 32), (12, 1056), (36, 1056)] := by
      decide +kernel
    obtain ⟨q, hq, rfl⟩ := shifted.mp hr
    have lim := box q hq
    rw [(lead_flags l).1 _ hl]
    constructor
    · simp only [Bool.eq_false_iff, ne_eq, cap, Bool.or_eq_true, Bool.and_eq_true,
          beq_iff_eq, down, Prod.ext_iff, Prod.fst_add]; omega
    apply check _ (vertex.mpr hl) <;> simp only [down, Prod.fst_add, Prod.snd_add] <;> omega
  rw [body, panel]
  constructor
  · rintro ⟨c, hc, pins⟩
    obtain ⟨hl, hr⟩ := (colored_append (fun p x y => (seam p x y).1)).mp hc
    obtain ⟨west, east, hw, ha, hb, he⟩ := read_leads l c hl pins
    exact ⟨west, east, _, (right c).mp hr, congrArg₂ List.cons hw.symm (congrArg (· :: []) ha.symm),
      congrArg₂ List.cons hb.symm (congrArg (· :: []) he.symm)⟩
  rintro ⟨west, east, c, hc, top, bot⟩
  obtain ⟨d, rfl⟩ := lift_color down c
  let x : Coloring := fun p _ => paint l.west w a e b p
  obtain ⟨hx, hp⟩ := write_leads l w a e b west east
  change [w, a] = [d (12, 32) (12, 32), d (36, 32) (36, 32)] at top
  change [b, e] = [d (12, 1056) (12, 1056), d (36, 1056) (36, 1056)] at bot
  simp only [List.cons.injEq, and_true] at top bot
  have same (p) (hl : Live leads p) (hr : Live ss p) : l.gate p = false ∧ x p p = d p p := by
    obtain ⟨off, mem⟩ := seam p hl hr
    refine ⟨off, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact top.1
    · exact top.2
    · exact bot.1
    · exact bot.2
  obtain ⟨y, hy, left, -⟩ := combine hx ((right d).mpr hc) same
  have read (p) (live : p ∈ (darts leads).map Prod.fst) : tap l y p = tap l x p := by
    have eq := left p (vertex.mp live)
    unfold tap
    split
    · next hg =>
      obtain ⟨q, hq⟩ := vertex.mp live
      exact eq.2 _ (cap_end l hq hg ▸ hq)
    exact eq.1
  refine ⟨y, hy, ?_⟩
  unfold boundary
  rw [read _ (by split <;> decide +kernel), read (64, 0) (by decide +kernel),
    read (127, 544) (by decide +kernel), read (64, 1087) (by decide +kernel)]
  exact hp

private def contact (l : Location) : Side → Point
  | .west => if l.west then (4, 544) else (0, 544)
  | .north => (64, 0)
  | .east => (127, 544)
  | .south => (64, 1087)

/-- The exact signed boundary relation of one crossing, including both horizontal caps. -/
theorem transfer (P : Plan) [DecidableEq P.Edge] (i j : ℕ) (hi : i < P.rows) (hj : j < P.cols)
    (w a e b : Bool) : P.patches.Allows i j w a e b ↔
      (j = 0 → w = false) ∧ (j + 1 = P.cols → e = true) ∧
      Crossing.Stack (Crossing.layers (Logic.maskAt P.cols P.bits i j)) [w, a] [b, e] := by
  let l := P.flags i j
  let d := Plan.origin i j
  have gate (p) (hp : Live (panel l.mask) p) : P.gate (d + p) = l.gate p := by
    obtain ⟨r, hr, rfl | rfl⟩ := live_iff.mp hp
    · exact (P.local_data i j r hr).1
    · exact (P.local_data i j r hr).2.1
  have inside (c : Coloring) : Colored (P.inside i j) P.gate P.invert c ↔
      Colored (panel l.mask) l.gate l.invert (pull d c) :=
    move d gate (fun r hr => (P.local_data i j r hr).2.2) c
  have pin (s : Side) (c : Coloring) :
      P.endValue c (P.pin i j s) = tap l (pull d c) (contact l s) := by
    have eq := Prod.mk.inj (P.pin_eq hi hj s)
    have pos : P.drawing.point (P.pin i j s) = d + contact l s := by
      change (if (P.pin i j s).2 then (P.pin i j s).1.val.b else (P.pin i j s).1.val.a) = _
      rw [eq.1, eq.2]
      cases s <;> simp only [contact, l, Location.pin] <;> split <;> rfl
    have live : Live leads (contact l s) := by
      apply vertex.mp
      cases s <;> simp only [contact] <;> (try split) <;> decide +kernel
    have localPin : Live (panel l.mask) (contact l s) := by
      obtain ⟨r, hr, e⟩ := live_iff.mp live
      exact live_iff.mpr ⟨r, List.mem_append_left _ hr, e⟩
    simp only [Plan.endValue, pos, gate _ localPin, (lead_flags l).1 _ live, tap, pull]
    split
    · next on =>
      congr 1
      change (if !(P.pin i j s).2 then (P.pin i j s).1.val.b else (P.pin i j s).1.val.a) = _
      rw [eq.1, eq.2]
      cases s with
      | west => cases hw : l.west <;> simp [contact, cap, hw] at on
      | north | south => simp [contact, cap] at on
      | east =>
        have he : (P.flags i j).east := by simpa [contact, cap, l] using on
        rw [Location.pin, ite_eq_left he]; rfl
    rfl
  have leads (c : Coloring) : P.patches.Leads i j (P.endValue c) w a e b ↔
      boundary l (pull d c) w a e b := by
    change P.endValue c (P.pin i j .west) = w ∧ P.endValue c (P.pin i j .north) = a ∧
      P.endValue c (P.pin i j .east) = e ∧ P.endValue c (P.pin i j .south) = b ↔ _
    simp only [pin, contact, boundary]
  rw [P.allows_iff hi hj]
  refine Iff.trans ?_ (Iff.trans (panel_iff l w a e b) ?_)
  · simp only [inside, leads]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨_, hc⟩
    rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := lift_color d c
    exact ⟨x, hc⟩
  simp only [l, Plan.flags, locatePatch, decide_eq_true_eq]

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.PanelTransfer
