# K × K is globally Kripke complete with respect to its frames

Call a bimodal frame a *frame for* $\mathbf K\times\mathbf K$ when every formula of $\mathbf K\times\mathbf K$ is valid on it; every product of two nonempty unimodal frames is one. For bimodal formulas $\varphi,\psi$ without the diagonal constant,

$$
\varphi\models^*_{\mathbf K\times\mathbf K}\psi
\quad\Longleftrightarrow\quad
\text{for every model } M \text{ based on a frame for } \mathbf K\times\mathbf K,\ M\models\varphi \text{ implies } M\models\psi .
$$

Here $M\models\theta$ means that $\theta$ is true at every world of $M$. The left-hand side quantifies over all models in which every formula of $\mathbf K\times\mathbf K$ is true at every world under the model's own valuation; the right-hand side only over models whose frame validates the whole logic.

This is completeness with respect to the frames for the logic. The stronger form with respect to product frames is [Global Kripke completeness of K × K over products](global-kripke-completeness-of-k-times-k.md).

## Depends on

- [Products and commutators of modal logics](products-and-commutators-of-modal-logics.md)
- [Global consequence for bimodal logics and frame classes](global-consequence-for-bimodal-logics.md)

## Expansion

This node is still to be broken down. Its published proof is the one Hampson, Kikot and Kurucz cite, Theorem 5.12 of Gabbay, Kurucz, Wolter and Zakharyaschev. A good expansion states and links the ingredients Kurucz's survey presents for products of $\mathbf K$ with itself, that the commutator $[\mathbf K,\mathbf K]$ is canonical, its axioms being Sahlqvist formulas (Proposition 19), and that it equals $\mathbf K\times\mathbf K$ (Theorem 21), together with a canonical-model argument for global consequence from a source that gives one.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, doi:10.1007/s11225-015-9647-7; [authors’ open-access copy](https://kuag19.github.io/homepage/diagundec.pdf), cited by the page numbers printed in that copy: §2, p. 6, the definition of a globally Kripke complete logic (consequence over the models of the logic agrees with consequence over the models based on its frames); §3, p. 9, the proof of Corollary 1, which states that $\mathbf K\times\mathbf K$ satisfies the hypotheses of Proposition 2, global Kripke completeness included, citing Theorem 5.12 of the book below.
- D. Gabbay, A. Kurucz, F. Wolter and M. Zakharyaschev, *Many-Dimensional Modal Logics: Theory and Applications*, Studies in Logic and the Foundations of Mathematics 148, Elsevier, 2003, Theorem 5.12 (as cited by Hampson, Kikot and Kurucz); not read here.
- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, doi:10.1016/S1570-2464(07)80018-8; read in the author's open-access copy at <https://kuag19.github.io/homepage/combi.pdf>, cited by the page numbers printed in that copy: Definition 10, p. 8 (the product of two Kripke complete logics is the logic of the products of their frames, so every such product frame validates it), Proposition 19, p. 17, and Theorem 21, p. 18 (for the Expansion).
