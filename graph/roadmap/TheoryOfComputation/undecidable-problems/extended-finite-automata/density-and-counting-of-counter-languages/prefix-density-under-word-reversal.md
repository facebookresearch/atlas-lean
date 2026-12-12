# Word reversal exchanges suffix-density and prefix-density

Let $L$ be any language over a finite alphabet $\Sigma$. Write $w^R$ for the
word $w$ read in reverse order and $L^R=\{w^R:w\in L\}$. Then

$$
\operatorname{pref}(L^R)=\Sigma^*
\quad\Longleftrightarrow\quad
\operatorname{suff}(L)=\Sigma^*.
$$

Here $\operatorname{pref}(K)$ consists of the words $u$ with $uv\in K$ for
some word $v$, and $\operatorname{suff}(K)$ consists of the words $u$ with
$vu\in K$ for some word $v$. All words are over $\Sigma$, and the empty word
is allowed.

## Depends on

- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)

## Proof depends on

None.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, [“On the Density of Context-Free and Counter Languages”](https://doi.org/10.1142/S0129054118400051), *International Journal of Foundations of Computer Science* 29(2), 233–250 (2018). [arXiv:1903.03001v1](https://arxiv.org/abs/1903.03001v1), §2, Definitions 1–2, and §3, proof of Corollary 4, second sentence.
