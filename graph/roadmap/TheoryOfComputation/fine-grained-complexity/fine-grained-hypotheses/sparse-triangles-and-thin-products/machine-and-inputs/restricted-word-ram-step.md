# One step of the restricted integer word RAM

Fix a word width $W\in\mathbb N$. A configuration consists of a zero-based instruction position $p\in\mathbb N$ and a memory $m$ with one $W$-bit word at each address in $\mathbb Z$. Write $[i]=m(i)$. For a word with unsigned value $u$, its signed value $s(u)$ is $u$ if $2u<2^W$, and $u-2^W$ otherwise. At width zero the only word is zero.

A program is a finite list of instructions. Its instruction at $p$ acts as follows:

- **Write one:** put the word for $1$ in cell $i$.
- **Add, subtract, or multiply:** put $[j]+[k]$, $[j]-[k]$, or $[j][k]$ in cell $i$, respectively. Values written are reduced modulo $2^W$.
- **Load:** copy cell $s([j])$ into cell $i$. **Store:** copy cell $j$ into cell $s([i])$. Both use the memory before the write.
- **Branch:** for a fixed target $l\in\mathbb N$, go to $l$ if $s([i])<0$, and to $p+1$ otherwise. The memory is unchanged.
- **Accept** or **reject:** return the indicated verdict. An out-of-list position acts as reject.

Each write leaves every other cell unchanged and advances to $p+1$. The cell names $i,j,k$ in the instruction text are arbitrary integers; only indirect addresses are read from words. The only data constant is $1$; division, shifts and bitwise operations are not instructions.

## Depends on

None.

## Proof depends on

None.

## Sources

- anthropics/formal-math, [`Instr`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L15-L25).
- anthropics/formal-math, [`Cfg, step`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/ThreeSumApsp/Machine/Steps.lean#L91-L112).
- anthropics/formal-math, [`The machine`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/docs/MACHINE.md#L32-L58).
