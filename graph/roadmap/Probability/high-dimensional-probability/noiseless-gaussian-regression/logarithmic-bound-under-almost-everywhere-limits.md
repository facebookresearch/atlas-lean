# Logarithmic integral bounds pass to almost-everywhere limits

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $\mu$ be a measure on a measurable space $A$. For $x\in[0,\infty]$ read $\log(1+x)$ with the real value of $x$, so that $x=\infty$ gives $\log1=0$. Let $f_0,f_1,f_2,\dots\colon A\to[0,\infty]$ be measurable functions and $F\colon A\to[0,\infty)$ a function with $f_j(a)\to F(a)$ in $[0,\infty]$ for $\mu$-almost every $a$. Let $R\in[0,\infty]$ satisfy

$$
\int\log\bigl(1+f_j\bigr)\,d\mu\le R\qquad\text{for every }j\ge1.
$$

Then

$$
\int\log\bigl(1+F\bigr)\,d\mu\le R.
$$

All integrals here are integrals of nonnegative functions, with values in $[0,\infty]$.

## Depends on

None.

## Proof depends on

- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Sources

- [Claimed proof of `OAI.CurrentProjection.log_lintegral_bound_of_ae_tendsto`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/ActualRow.lean#L243-L260).
- [*Replacing Gaussian observations in memory-constrained inference*, proof of Proposition 3.2, p. 13](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf#page=13): claimed (preprint, 27 Sep 2026).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
