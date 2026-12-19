# Nineteen polyominoes simulate white-bordered Wang tilings

For every finite set $\mathcal W$ of Wang tiles with a distinguished white edge color, one can compute a set $P_{\mathcal W}$ of nineteen edge-connected polyominoes, each simply connected, such that translated copies of $P_{\mathcal W}$ tile some rectangle if and only if $\mathcal W$ tiles some white-bordered rectangle.

The source sketches the construction by arranging the simulated Wang tiles as diamonds, applying the eleven-polyomino simulation, and adding eight distinct border polyominoes whose periodic outer boundary closes exactly the white-bordered rectangular simulations.

## Depends on

- [Generalized Wang tiles](generalized-wang-tiles.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Proof depends on

- [Eleven polyominoes simulate Wang tilings](eleven-polyominoes-simulate-wang-tilings.md)

## Expansion

The source omits the details after its sketch. A complete expansion should specify the diamond Wang tiles and all eight border polyominoes, prove that the border pieces can occur only in the required periodic rectangular frame, and prove both directions between white-bordered Wang tilings and rectangular tilings by the nineteen polyominoes.

## Sources

- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41, 2014, pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008); the proof of Theorem 3.5 in arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)).
- Nicolas Ollinger, "Tiling the Plane with a Fixed Number of Polyominoes", in *Language and Automata Theory and Applications (LATA 2009)*, Lecture Notes in Computer Science 5457, pp. 638–647, 2009, doi:[10.1007/978-3-642-00982-2_54](https://doi.org/10.1007/978-3-642-00982-2_54); Section 3 and Theorem 4 in the author manuscript HAL hal-00335781v1.
