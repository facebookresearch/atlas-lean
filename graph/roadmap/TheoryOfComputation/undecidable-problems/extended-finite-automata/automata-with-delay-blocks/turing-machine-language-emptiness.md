# Emptiness of the language accepted by a Turing machine is undecidable

For a Turing machine $M$ with input alphabet $\Sigma$, let $L(M)$ consist of the words in $\Sigma^*$ on which $M$ reaches its accept state. The language

$$
E_{\rm TM}=\{\langle M\rangle : M\text{ is a Turing machine and }L(M)=\varnothing\}
$$

is undecidable: no Turing machine halts on every input and decides membership in $E_{\rm TM}$. Emptiness asks whether **no input is accepted**. The machine may reject some or all inputs by halting, and it may run forever on others.

## Proof idea

Given $M$ and $w$, Sipser constructs a machine that rejects each input different from $w$ and simulates $M$ on $w$ for the remaining input. Its accepted language is nonempty exactly when $M$ accepts $w$. A decision procedure for emptiness would therefore decide acceptance of a given input.

## Depends on

- [The single-tape Turing machine for computation histories](computation-history-machine.md)
- [Accepting computation histories and legal steps](accepting-computation-history.md)

## Proof depends on

- [Acceptance of a given input by a Turing machine is undecidable](turing-machine-input-acceptance.md)

## Sources

- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage, 2013, §3.1 (the language recognized by a machine) and §5.1, Theorem 5.2 and its proof.
