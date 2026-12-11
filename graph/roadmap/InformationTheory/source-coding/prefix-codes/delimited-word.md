# Delimited codeword

For a body encoding `e : α → List γ` and a delimiter map `d : β → γ`,
the codeword of `x = (a, b)` is `e a ++ [d b]`: the body word of `a` followed by the single letter
`d b`.

## Sources

- Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008), doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events".
