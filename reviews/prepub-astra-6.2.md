# astra (118 s)

**Package verdict: FIXABLE. Theorem 1 and Theorem 2 are both CORRECT, including their equality cases.** The odd-\(q\) bounds and the exact value at \(\varepsilon=0\) are also correct. I found one false assertion about the second quadratic root, one missing permutation qualification in the citation metadata, and several places where the summaries claim more than the proof or scripts establish.

I reviewed the supplied text, source code, and `check_certificate.out` by inspection. I did not run commands or consult external sources.

### Theorem 1 — CORRECT

- **Symmetrisation and reduction to exact collision probability** (`NOTE.md:33–40`). Both inequalities have the stated direction. In fact,
  \[
  \|m\|_2^2=\varepsilon+\tfrac14\|p-r\|_2^2,\qquad
  \|m_t\|_2^2=\tfrac1q+(1-t)^2\bigl(\|m\|_2^2-\tfrac1q\bigr).
  \]
  If \(\|m\|_2^2>\varepsilon\), reaching the target requires \(t>0\). Then \(m\ne u\), so \(H(u)>H(m)\), and concavity gives a strict entropy increase. This also covers the target \(\varepsilon=1/q\), where one can take \(t=1\).
- **Exclusion of zero coordinates** (`NOTE.md:45–55`). In the unequal-positive-values case, the correction equation has derivative \(2(a-b)\ne0\) in \(s\) at the origin and defect \(O(t^2)\) at \(s=0\). Its small root is therefore \(O(t^2)\). The old positive coordinates cost \(O(t)\) in entropy and the new coordinate gains \(t\log(1/t)\). In the uniform-on-support case the displayed constraint reduces to \(s^2-ts+t^2-t/k=0\). Its positive root is \((t+\sqrt{4t/k-3t^2})/2\sim\sqrt{t/k}\). The linear terms of order \(\sqrt t\) cancel, the quadratic cost is \(O(t)\), and both modified support coordinates stay positive. These cases exhaust the boundary for \(c<1\).
- **Lagrange multipliers and second order** (`NOTE.md:57–68`). The gradients are independent. Strict convexity gives at most two intersections of \(g\) with a horizontal line. At the larger root \(a\), \(g'(a)\) strictly exceeds the zero secant slope between \(b\) and \(a\). Two copies of \(a\) would therefore give the tangent vector \(e_i-e_j\) strictly positive Lagrangian curvature. The sign in this argument is correct. Compactness gives existence, and normalisation and \(c\) determine the one-large-coordinate law uniquely up to permutation.
- **Equality** (`NOTE.md:27`, `NOTE.md:70–72`). Strict concavity first forces \(p=r\). The fixed-\(c\) result then forces the same relabelling of \(D_\varepsilon\) for both marginals. Conversely every such pair attains the bound. At \(1/q\) the law is uniform, and at \(1\) both marginals are the same point mass. The error at `NOTE.md:28–29` concerns the accompanying root commentary.

### Theorem 2 — CORRECT

For \(0<\varepsilon<1/q\), the signs and constants at `NOTE.md:96–104` check out. The identity \(\lambda(h-\ell)=\log(h/\ell)\) gives both expressions for \(\kappa\). For each finite \(b\ge0\), strict concavity gives the unique maximiser \(a^*(b)=e^{-1-\kappa-\lambda b}>0\). This also disposes of the entire edge \(a=0\), including the origin.

The global step at `NOTE.md:104–113` is valid. The sign of \(G^{*\,\prime\prime}(b)\) is the sign of \(Cbe^{-\lambda b}-1\) for \(C>0\). That expression has at most two zeros, so Rolle’s theorem gives at most three distinct zeros of \(G^{*\,\prime}\). The prescribed stationary points \(\ell,h\) have equal values, forcing a third zero strictly between them. All three are crossings: a tangency would supply a zero of \(G^{*\,\prime\prime}\) in addition to the two already forced between consecutive zeros. The endpoint signs of \(G^{*\,\prime}\) now give the claimed monotonicity. Continuity at \(b=0\) and strict increase up to \(\ell\) exclude the other boundary edge. Thus the certificate holds on the **whole nonnegative quadrant**, with precisely the two claimed equality pairs.

Summing the certificate and imposing \(\sum p_i=1\) forces exactly \(q/2\) copies of each pair (`NOTE.md:115–118`). At \(\varepsilon=0\), the separate disjoint-support proof correctly forces complementary half-sized supports and uniformity on both (`NOTE.md:92–96`).

### Odd \(q\) — CORRECT as a partial result

At `NOTE.md:122–125`, equality in the positive-\(\varepsilon\) certificate would require an integer count equal to \(q/2\). The feasible set is compact, so its **maximum** is strictly below the certificate value. At zero, writing \(s=|\operatorname{supp}p|\) gives \(H(p)+H(r)\le\log(s(q-s))\). The largest integer product is \((q^2-1)/4\), attained precisely by uniform laws on complementary supports of sizes \((q-1)/2\) and \((q+1)/2\), in either order.

`NOTE.md:128–129` explicitly allows three stationary pair types and leaves the optimiser classification open. The phrase “return two-block optima” two lines earlier is stronger than the numerical evidence.

### Required fixes before publication

1. **Correct the second-root assertion** (`NOTE.md:28–29`). At \(\varepsilon=1/q\) the roots coincide and the common law **is** the maximiser for every \(q\). For \(q\ge3\), the distinct smaller root gives a nonmaximising interior critical point only for \(1/q<\varepsilon<1/(q-1)\). At \(\varepsilon=1/(q-1)\) it gives a zero coordinate, outside the differentiable Lagrange argument. For \(q=2\) the two roots give permutations of the same law. The simplest repair is to keep the sentence identifying the larger root and delete the parenthetical.

2. **State attainment in terms of the labelled marginals** (`CITATION.cff:11–12`, `README.md:15`). Add “up to a common permutation of the alphabet” to the CFF’s Theorem 1 claim. In the README replace “Y is X with the halves swapped” with “the law of \(Y\) assigns \(\ell\) to the first half and \(h\) to the second.” The present wording can assert a deterministic coupling, which generally violates independence. `NOTE.md:86–92` has the correct statement.

3. **Scope the proof summaries to the interior** (`README.md:22–28`). The zero-coordinate exclusion and the two-distinct-values argument apply for \(1/q<\varepsilon<1\). The displayed \(G\)-certificate applies for \(0<\varepsilon<1/q\), since \(\log(h/\ell)\) is undefined at \(\varepsilon=0\). Add the endpoint arguments in a sentence. State \(q\ge2\) in the standalone summaries (`README.md:7–14`, `CITATION.cff:10–12`). The log convention is consistent in the note, README, and code. Add “natural logarithms” to the CFF abstract so its numerical units are explicit there too.

4. **Describe the odd-\(q\) output as candidates** (`NOTE.md:126–131`, `code/search_eps_lt_1_over_q.py:5–17`). The script tries 80 starts at each of four interior \(\varepsilon\) values per \(q\). It prints the best accepted objective and the coordinate pairs rounded to four decimals. It neither tests for two pair types nor computes a two-block optimum. Use “the best candidates found for \(q=3,5\) appeared two-block at the displayed precision.” For even \(q\), agreement with the theorem is a comparison of printed values. Only the certificate output was supplied here, so I could check the two quoted **formula** values but could not independently confirm the corresponding SLSQP outputs.

5. **Give the actual coverage of the upper-regime search** (`README.md:45`, `NOTE.md:82`, `code/search_eps_ge_1_over_q.py:12–31`). The two-level scan covers \(q=3,4,5,6,8,10\). The 60-start SLSQP search covers \(q=3,4,5,6\). Both skip the endpoints, and neither tests \(q=2\). The `DIFF` flag detects only a numerical value *above* the hypothesis. It stays blank even if all starts fail. If reporting agreement from this flag, require a successful feasible run and check the absolute difference. Otherwise describe the script as printing values for comparison.

6. **Align the certificate script’s description with its assertion** (`code/check_certificate.py:1`, `code/check_certificate.py:13–16`). It checks a finite grid in \([0,3]^2\), including both axes, with tolerance \(10^{-12}\). It evaluates and prints the entropy formula without independently checking that value. Change “and of the value” to “and prints the predicted value,” and make the printed inequality match the asserted tolerance. All differences in the supplied `.out` are negative.

7. **Keep the provenance and date claims verifiable** (`NOTE.md:3–7`, `NOTE.md:77–80`, `README.md:7–8`, `README.md:34–38`, `README.md:55–58`, `CITATION.cff:14–20`). The package credits Nikita, discloses AI authorship, disclaims priority for the fixed-index result, and restricts its search claim to named venues. Nothing supplied establishes priority for Theorem 2. The cited paper and Fable report were not included in this review, so I cannot verify the precise literature attribution or the earlier verdict. The stated review environment is **27 November 2026**. A planned release on the 28th is consistent with that, but completed searches and MO answer counts should carry the date they were actually checked.

