# Concatenation under a cyclic substitution

Let $h_0,\ldots,h_{p-1}$ be a nonempty cycle of morphisms on finite words over an alphabet $\Gamma$. For a starting phase $i$, let $H_i$ act on a word by replacing the letter in position $k$ (numbered from zero) by its image under $h_{(i+k)\bmod p}$ and concatenating the images in order. Then for any finite words $u,v$ and $0\le i<p$,

$$
H_i(uv)=H_i(u)\,H_{(i+|u|)\bmod p}(v).
$$

The next phase is determined by the number of letters in the input prefix $u$, not the length of its image.

## Depends on

- [Periodically iterated morphisms (PD0L systems)](periodically-iterated-morphisms-pd0l-systems.md)

## Proof depends on

None.

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), Lemma 1.2.
