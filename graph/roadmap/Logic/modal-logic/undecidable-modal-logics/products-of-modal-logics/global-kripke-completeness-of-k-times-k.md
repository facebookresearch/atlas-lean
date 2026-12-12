# Global Kripke completeness of K × K over products

Let $\mathcal P$ be the class of products of two arbitrary nonempty unimodal Kripke frames. For bimodal formulas $\varphi,\psi$ without the diagonal constant,

$$
\varphi\models^*_{\mathbf K\times\mathbf K}\psi
\quad\Longleftrightarrow\quad
\varphi\models^*_{\mathcal P}\psi.
$$

In particular, testing global consequence for this logic on the product frames gives the same relation as quantifying over all models that satisfy the logic globally.

## Depends on

- [Products and commutators of modal logics](products-and-commutators-of-modal-logics.md)
- [Global consequence for bimodal logics and frame classes](global-consequence-for-bimodal-logics.md)

## Proof depends on

- [K × K is globally Kripke complete with respect to its frames](k-times-k-is-globally-kripke-complete.md)
- [Countable rooted frames for \[K, K\] are p-morphic images of product frames](rooted-commutator-frames-are-p-morphic-images.md)

## Expansion

This node is still to be broken down, into one remaining step. [Global Kripke completeness with respect to the frames for the logic](k-times-k-is-globally-kripke-complete.md) reduces the left-hand side to models based on frames for $\mathbf K\times\mathbf K$. What is left is to pass from such a model to one based on a product frame: a model based on a frame for $\mathbf K\times\mathbf K$ in which $\varphi$ is true at every world and $\psi$ fails at some world is to be replaced by a model based on a frame in $\mathcal P$ with the same two properties. Hampson, Kikot and Kurucz take this step in the proof of Proposition 2, where they assume, after invoking global Kripke completeness, that the model is based on a product frame. A good expansion states it on a page of its own, from a source that proves it; the passage to product frames is where [Kurucz's Lemma 22](rooted-commutator-frames-are-p-morphic-images.md) enters, as it does at the level of validity in Kurucz's proof of Theorem 21.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, doi:10.1007/s11225-015-9647-7; [authors’ open-access copy](https://kuag19.github.io/homepage/diagundec.pdf), cited by the page numbers printed in that copy: §2, p. 6 (global Kripke completeness), and §3, pp. 8–9 (in the proof of Proposition 2, the passage from a model of the product logic to a model based on a product frame; its application to $\mathbf K\times\mathbf K$ in the proof of Corollary 1).
- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, doi:10.1016/S1570-2464(07)80018-8; read in the author's open-access copy at <https://kuag19.github.io/homepage/combi.pdf>, cited by the page numbers printed in that copy: Theorem 21 and its proof, with Lemma 22, p. 18.
