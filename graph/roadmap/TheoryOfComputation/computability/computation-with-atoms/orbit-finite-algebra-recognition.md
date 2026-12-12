# Orbit-finite algebra recognition of atom languages

An *orbit-finite algebra* consists of an orbit-finite universe $U$ and a finite family of finitely supported operations $f_i:U^{n_i}\to U$ of finite arities $n_i$. Terms are finite trees whose internal nodes are these operations and whose leaves are variables or constant operations.

For an input alphabet $A\subseteq U$ and distinguished values $\mathsf{true},\mathsf{false}\in U$, the algebra *recognizes* a language $L\subseteq A^*$ when for every input length $n$ there is a term $t_n$ with $n$ variables such that, for every word $w\in A^n$, $t_n[w]=\mathsf{true}$ exactly when $w\in L$ and $t_n[w]=\mathsf{false}$ otherwise. The recognizing terms may depend on $n$, so this is nonuniform recognition.

## Depends on

- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, B. Klin, S. Lasota and S. Toruńczyk, “Turing Machines with Atoms”, *LICS 2013*, [doi:10.1109/LICS.2013.24](https://doi.org/10.1109/LICS.2013.24), §III-B, “Algebras as a model of local computation”.
