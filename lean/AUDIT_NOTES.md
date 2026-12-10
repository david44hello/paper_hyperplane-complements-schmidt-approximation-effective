# Proof notes for the frozen v1.05 paper

## Sparse elimination and height

The pivot is placed first and normalized to one. Filling that coordinate with the negative dot product of the remaining row coefficients with the free coordinates gives a linear map onto the kernel. Projection onto its tail is a left inverse. The height estimate uses Mathlib’s projective height under coordinate selection. Mathlib’s logarithmic height here is the relative height over the field. The paper’s absolute height is obtained by dividing by the field degree.

A bounded projective coefficient vector can be normalized at any nonzero coordinate. The height of every resulting entry is bounded because that entry and the normalized one are a coordinate selection. Northcott finiteness gives a finite set of possible entries. Its finite cartesian power parametrizes every admissible kernel, and rescaling preserves that kernel. This proves finiteness as a mathematical statement. Implementing a bounded-height field-element enumerator is a separate task.

## Sorted rows and terminal dimensions

The greedy algorithm selects a row precisely when it raises the dimension of the span of the preceding rows. The sum of its indicators is the rank of the prefix. Summation by parts recovers the weighted prefix from the successive drops in the sorted local values. The capacity inequalities therefore bound every prefix through the full-span cutoff. Beyond it, the greedy indicators vanish and the difference from the cutoff value is nonpositive.

The Levin bound uses a basis of the dual of the terminal vector space. Each restricted row is a scalar multiple of its labelled basis element. All rows outside a fixed class lie in the kernel of that coordinate functional. More than m such rows would span the whole dual by subgeneral position, a contradiction. Every class therefore has at least q−m elements. Summing the disjoint class sizes gives the stated floor bound. The rational points reaching such a class decomposition in Proposition 3.5 require the additional effective unit-equation theorem used by the paper.

## Endpoint sharpness

For the determinant calculation, order the positive node exponents decreasingly and the distinguished list of column exponents increasingly. Strict rearrangement gives the identity permutation as the unique least exponent. Increasing one or more column exponents strictly increases the exponent for each permutation. Factor the least power of the integer base from the signed sum. Its coefficient is one and every remaining term is divisible by the base. This works equally for a composite base, hence in particular for n!+1. The argument gives the nonzero determinant required in the paper without any lower bound on the size of the dominant monomial.

The endpoint forms have integer entries, including an entry equal to one. At a finite place where the parameter u has absolute value one, the coordinate and row norms and the absolute value of every evaluation on (u,1,…,1) are one. The fixed unit coordinate makes the corresponding projective parametrization injective.

## Non-real algebraic approximation

The proof works with actual rational polynomials of degree at most n. Since the minimal polynomial has degree greater than n, evaluation has trivial kernel on this space. For a proportional subspace V, the map from V × V taking (P,Q) to P+XQ is injective. A kernel element would give a nonzero common evaluation multiplied by both z and its distinct conjugate. The image lies in degree at most n+1. Comparing dimensions proves the half-degree bound. Dividing evaluations by the evaluation of a fixed nonzero member of V embeds V linearly in the intersection of the simple field with the image of the reals in the complexes. Taking the supremum over the admissible ranks yields the non-real exponent dichotomy.

For degree two, the determinant of the two evaluations factors as the difference of the two arguments times a linear combination of 1, their sum and their product. The coefficients are rational cross-product coordinates. Every rational three-vector occurs as such a cross product, and a nonzero cross product is equivalent to independence. This gives both directions of the exact criterion.

For transfer to root separation, bound the difference of each pair of powers at the evaluation point and a nearby root. Sum over the integer coefficients and use the exact radius ‖z‖+1. One power of the coefficient-height bound is lost when dividing by it, giving the usual increase of one in the approximation exponent.

## Conditional boundary

The companion independently restates the same public prior-work input used in the recurrence formalization. It records genuine number-field finite and infinite places, linearly independent frames, their local product, the discriminant, prime norms, and the announced explicit threshold. None of the eight challenge targets takes this proposition as a hypothesis. In the conditional one-step result the Northcott collection is defined before the place sets and local assignments are quantified, making its dependence on only the field and the row list explicit.
