# Three coordinate magnitudes determine a coded quaternion

Let $\Sigma=\{x_1,\ldots,x_n\}$ with $n>0$, and let $c:\Sigma^*\to\{a,b\}^*$ be the
word morphism $c(x_k)=a^k b$ for $1\le k\le n$. Let $q$ be the morphism from binary words
to rational unit quaternions determined by

$$
q(a)=(3+4\mathbf i)/5,\qquad q(b)=(3+4\mathbf j)/5.
$$

Write $q(c(w))=r+x\mathbf i+y\mathbf j+z\mathbf k$ for $w\in\Sigma^*$.
Within the set of quaternions $q(c(w))$, the triple $(|r|,|x|,|y|)$ uniquely determines
the quaternion. In the matrix representation of §4, these are the absolute values of the
first three entries of the top row. The domain here is the image of the delimited code $c$,
not all binary words.

## Expansion

Separate the sign changes under reversal and inversion of the individual generators (Lemma 2)
from the step in Lemma 3 that excludes the other sign choices in the coded image using
freeness of the quaternion group. Record these prerequisites for this particular word code.

## Sources

- P. C. Bell and M. Hirvensalo, [“On injectivity of quantum finite automata”](https://doi.org/10.1016/j.jcss.2021.05.002), *J. Comput. System Sci.* 122 (2021), 19–33. [Author version](https://arxiv.org/abs/1907.01471v2), §4 (the maps $\gamma_1,\gamma_2$ and equation (1)), §5, Lemmas 2 and 3, including the footnote in the proof of Lemma 3 distinguishing the coded image from all binary words.
