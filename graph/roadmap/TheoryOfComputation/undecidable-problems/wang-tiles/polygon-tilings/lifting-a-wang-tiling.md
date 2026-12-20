# Lifting a Wang tiling to a polygon tiling

Given a set of signed Wang tiles and a tiling of the plane with them, one can construct a tiling of the plane with the associated wheel, shuriken and staple (Lemma 3.1).

In the reduction from unsigned translation-only tiles, Lemma 2.2 supplies a signed tiling with a common orientation up to a single global isometry. In that orientation, a wheel at each grid cell is rotated to expose the four glues of the selected tile; shurikens and staples fill the gaps. The wheel encoding distinguishes a reflected glue from an unreflected one (§3.1).

## Depends on

- [Signed free Wang tiles](signed-free-wang-tiles.md)
- [The wheel, shuriken and staple](wheel-shuriken-staple.md)

## Proof depends on

- [From unsigned translation-only to signed free Wang tiles](unsigned-to-signed.md)

## Sources

- Erik D. Demaine and Stefan Langerman, [“Tiling with Three Polygons Is Undecidable”](https://doi.org/10.4230/LIPIcs.SoCG.2025.39), *SoCG 2025*, LIPIcs 332, article 39, §2, Lemma 2.2, p. 39:4, and §3.1, Figures 4–5 and Lemma 3.1, pp. 39:5–7.
