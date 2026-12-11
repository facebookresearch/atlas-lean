# Sensitivity project: change one measurement choice

A report should tell its reader which difference comes from the reference data and which comes from the indicator. Start with corpus I in the [worked reference lists](one-more-citation.md). Submit its count vector, not just its h-index, and change one assumption at a time.

## Coverage and time

1. With all four eligible sources, reproduce the original vector and its arithmetic mean. Explain why D is in the denominator.
2. Suppose only U and V are indexed in a second database. The same target set now gives **(2, 2, 2, 0)**: the mean falls from **2 to 1.5**, but the h-index stays **2**. If a narrower citing-year window admits only U, the vector is **(1, 1, 1, 0)** and the h-index is **1**. State which pairs left the set. Neither comparison is insertion of one edge with everything else fixed.
3. Return to full coverage. Suppose a new record for W uses a different identifier. Report what evidence would justify matching it to W before counting; keep a genuinely unresolved match unresolved. The claim that a database captures every citation, including those from books or in another language, is empirical. It does not follow from any counting identity.

## Normalization and interpretation

For a nonempty corpus, a different indicator compares each work's count with a **positive** reference mean for a specified field and publication year, then averages the ratios. It is not an h-index, nor is it generally a ratio of two corpus means. If an expected count is zero or unavailable, the ratio exercise below is undefined for that reference choice; do not silently discard the target.

Keep the original counts **(3, 3, 2, 0)**. With illustrative reference means **(2, 2, 2, 2)** the mean normalized citation score is **1**. Change only the reference mean for C, giving **(2, 2, 4, 2)**. The score becomes **7/8**: the four ratios are 1.5, 1.5, 0.5 and 0. By contrast, dividing the total observed count by the total expected count gives **8/10 = 4/5**. Nothing about the target works or their raw h-index changed. Say what comparison group would justify the chosen denominators; the numbers here are inputs, not estimates of real field means.

**Hand in:** identify the corpus and source keys, date window, treatment of duplicates and missing records, raw counts, reference means and indicator name. Give one changed conclusion and one unchanged conclusion, pointing to the row or denominator responsible. End with one inference the report does *not* license: a citation indicator is not proof of research quality. No ranking of people is part of this project.

## Sources

- [OpenStax, *Introductory Statistics 2e*](https://openstax.org/books/introductory-statistics-2e/pages/2-5-measures-of-the-center-of-the-data), §2.5, “Measures of the Center of the Data” (arithmetic mean).
- L. Waltman et al., [*Towards a new crown indicator: an empirical analysis*](https://doi.org/10.1007/s11192-011-0354-5), §2, Eqs. (1) and (2): ratio of averages versus mean normalized citation score. The sensitivity calculation uses Eq. (2), with positive illustrative reference means.
