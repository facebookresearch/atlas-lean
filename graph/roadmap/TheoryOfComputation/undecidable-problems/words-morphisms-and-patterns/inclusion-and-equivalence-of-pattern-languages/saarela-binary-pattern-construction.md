# Saarela's binary pattern construction

The construction in §3 of Saarela's paper starts with two binary patterns $U,V$ that may contain terminals. Formula (1) gives two terminal-free patterns $U',V'$ using a morphism that fixes the old variables and replaces the two letters by fresh variables. The construction adds other variables and repeated factors; replacing the two letters alone is not the construction.

## Expansion

Separate the two verification steps for the patterns in (1): preservation of inclusion under non-erasing substitutions (Lemma 9), and preservation of a failure of inclusion (Lemma 10). Both concern the binary terminal alphabet and the same constructed pair.

## Depends on

- [Pattern](pattern.md)
- [Non-erasing pattern language](non-erasing-language.md)

## Proof depends on

This node has no separate proof prerequisites.

## Sources

- Aleksi Saarela, [“Hardness Results for Constant-Free Pattern Languages and Word Equations”](https://doi.org/10.4230/LIPIcs.ICALP.2020.140), ICALP 2020, §3, Example 8, construction (1) and Lemmas 9–10, pp. 140:6–140:9.
