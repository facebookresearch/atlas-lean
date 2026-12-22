# Empirical cross-entropy odds recover a likelihood ratio

Fix an observed symbol $x$ and draw identically distributed labeled observations with pairwise
independence across draws. The symbol space has measurable singletons and decidable equality;
labels are bits. Suppose the probabilities of $(x,1)$ and $(x,0)$ are $p/2$ and $q/2$ with
$p,q>0$, as in balanced sampling from two classes. Almost surely, eventually both labels
occur at $x$ for measurable draws on a probability space. Empirical logarithmic loss there
has a unique minimizer, the observed positive fraction $h_n$, and $(1-h_n)/h_n$ tends to $q/p$.
Loss is divided by sample size,
which does not affect its minimizer; predictions are taken in the open unit interval.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part III, Exercise III.11, displayed classifier-odds limit, p. 331, for i.i.d. samples and a single positive-mass observation cell; the version under pairwise independence is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
