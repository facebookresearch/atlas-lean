# Conditional bitwise description length

Fix an efficient universal machine $U$ with random access to a finite binary description $d$ and an auxiliary string $y$. For $x\in\{0,1\}^*$ write $x_{|x|+1}=\bot$ for its end marker. The **conditional bitwise description length** $K_U(x\mid y)$ is the minimum of $|d|$ such that for every $1\le i\le |x|+1$, $U^{d,y}(i)$ halts with output $x_i$. There is no time bound. The unconditional version $K_U(x)$ has empty auxiliary input. Descriptions are plain binary strings, not prefix-free programs.

## Depends on

- [KT complexity and the minimum KT problem](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)

## Proof depends on

None.

## Sources

- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek and Detlef Ronneburger, [“Power from Random Strings”](https://doi.org/10.1137/050628994), *SIAM Journal on Computing* 35 (2006), §2, Definition 7 and the following discussion of symbol output versus recognition.
- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis and Yuichi Yoshida, [“One-Tape Turing Machine and Branching Program Lower Bounds for MCSP”](https://doi.org/10.4230/LIPIcs.STACS.2021.23), STACS 2021, §4, footnote 6 and Lemma 28.
