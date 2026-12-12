# Decimal numerals with non-digit delimiters decode uniquely

Encode each entry `(n, b)` of
a list as the decimal numeral `Nat.toDigits 10 n` followed by the letter `d b`. If the delimiter
map `d` is injective and no letter `d b` is a decimal digit, then distinct lists have distinct
encodings.

## Sources

- Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008), doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events".
