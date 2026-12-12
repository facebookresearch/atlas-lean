# Countable rooted frames for [K, K] are p-morphic images of product frames

Let $\mathfrak F=\langle W,R_1,R_2\rangle$ be a bimodal frame such that

- $W$ is countable;
- $\mathfrak F$ is rooted: some $r\in W$ reaches every point of $W$ in finitely many (possibly zero) steps along $R_1\cup R_2$;
- every formula of the commutator $[\mathbf K,\mathbf K]$, the least bimodal normal logic containing the commutativity and Church–Rosser axioms, is valid on $\mathfrak F$.

Then there are unimodal frames $\mathfrak F_1=\langle W_1,S_1\rangle$ and $\mathfrak F_2=\langle W_2,S_2\rangle$ and a surjective map $f\colon W_1\times W_2\to W$ that is a p-morphism from the product frame $\mathfrak F_1\times\mathfrak F_2=\langle W_1\times W_2,\bar S_1,\bar S_2\rangle$ onto $\mathfrak F$: for $i=1,2$ and all points $x,y$ of the product,

- if $x\mathrel{\bar S_i}y$ then $f(x)\mathrel{R_i}f(y)$ (forth), and
- if $f(x)\mathrel{R_i}v$ then $x\mathrel{\bar S_i}y$ and $f(y)=v$ for some $y$ (back).

## Depends on

- [Products and commutators of modal logics](products-and-commutators-of-modal-logics.md)

## Informally uses

- [Bounded morphism](../../kripke-semantics/bounded-morphism.md)

## Sources

- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, doi:10.1016/S1570-2464(07)80018-8; read in the author's open-access copy at <https://kuag19.github.io/homepage/combi.pdf>, cited by the page numbers printed in that copy: Lemma 22, p. 18, stated for any two Kripke complete Horn axiomatisable unimodal logics (the product frame being a frame for their product), with $\mathbf K$ among the examples of such logics listed on the same page; Kurucz refers its step-by-step proof to Gabbay, Kurucz, Wolter and Zakharyaschev, *Many-Dimensional Modal Logics* (2003), Lemmas 5.2 and 5.8, not read here.
- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, doi:10.1007/s11225-015-9647-7; [authors’ open-access copy](https://kuag19.github.io/homepage/diagundec.pdf), §2, p. 6, the definition of a rooted frame.
