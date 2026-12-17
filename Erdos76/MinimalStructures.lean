module

public import Erdos76.Definitions
public import Erdos76.FractionalDuality
public import Erdos76.UpperBound
public import Erdos76.AlmostBipartite
public import Erdos76.Pentagon
public import Erdos76.Lemma1Soundness
public import Erdos76.Lemma2Soundness

/-!
# Critical-Path Synthesis of Theorems 2.4 & 2.6 (`arXiv:2008.05311` §§2–5)

Authors: Tyler Wildberger and Anugya Sood (Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Combines all four unconditionally verified pillars (`0` `sorry`s, `0` custom axioms, `0`
`native_decide`):
- **Pillar B (`Erdos76/Pentagon.lean` & `Erdos76/AlmostBipartite.lean`)**: Lemma 2.11 / Theorem 5.1
  `lem_pentagon` & `thm_pentagon`, Propositions 5.2–5.4, Lemmas 5.5–5.8, Proposition 4.1
  `prop_min_four_applicable`, Proposition 4.2 `prop_cover_k_triangles`, Lemma 2.7
  `lem_almost_bip_step_of_n_four`, and Section 6 `prop_almost_bip_extremal_bound_of_n_four`.
- **Pillar C (`Erdos76/Lemma1Soundness.lean` & `NFour1..3c`)**: Companion Paper `arXiv:2008.05313`
  Theorem 1.1 / Theorem 2.8 (`thm_n_four_proved`).
- **Pillar D (`Erdos76/Lemma2Soundness.lean` & `AlmostBipSmallN.lean`)**: `arXiv:2008.05311`
  Lemma 2.10 (`lem_computer_proved`).
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

section CriticalPathSynthesis

/-- Iterated density-descent chain (`0` `sorry`s): from any `G : SimpleGraph (Fin n)` ($n \ge 2$)
with $\operatorname{pack}(G) \le n(n - 1) / 4$, `exists_deleteVertex_fpack_density_le` produces a
chain `seq : (j : ℕ) → SimpleGraph (Fin j)` ending at `seq n = G` such that every step $2 \le j < n$
is a single-vertex deletion `seq j = deleteVertex (seq (j + 1)) u` and every level $2 \le j \le n$
satisfies $\operatorname{pack}(\mathrm{seq}\, j) \le j(j - 1) / 4$. -/
theorem exists_low_fpack_chain :
    ∀ {n : ℕ}, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      fpack G ≤ (n : ℝ) * ((n : ℝ) - 1) / 4 →
        ∃ seq : (j : ℕ) → SimpleGraph (Fin j),
          seq n = G ∧
          (∀ j : ℕ, 2 ≤ j → j < n → ∃ u : Fin (j + 1), seq j = deleteVertex (seq (j + 1)) u) ∧
          (∀ j : ℕ, 2 ≤ j → j ≤ n → fpack (seq j) ≤ (j : ℝ) * ((j : ℝ) - 1) / 4) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro G hG
    refine ⟨fun j ↦ if h : j = 2 then h ▸ G else ⊥, by simp, ?_, ?_⟩
    · intro j hj1 hj2
      omega
    · intro j hj1 hj2
      have hj : j = 2 := by omega
      subst hj
      simpa using hG
  | succ k hk ih =>
    intro G hG
    have hG' : fpack G ≤ (1 / 4 : ℝ) * (k : ℝ) * ((k : ℝ) + 1) := by
      push_cast at hG
      linarith
    obtain ⟨u₀, hu₀⟩ := exists_deleteVertex_fpack_density_le hk G (1 / 4 : ℝ) hG'
    have hu₀' : fpack (deleteVertex G u₀) ≤ (k : ℝ) * ((k : ℝ) - 1) / 4 := by linarith
    obtain ⟨seq₀, htop₀, hstep₀, hpack₀⟩ := ih (deleteVertex G u₀) hu₀'
    let seq : (j : ℕ) → SimpleGraph (Fin j) :=
      fun j ↦ if h : j = k + 1 then h ▸ G else seq₀ j
    refine ⟨seq, by simp [seq], ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hjk : j = k
      · subst hjk
        refine ⟨u₀, ?_⟩
        simp [seq, htop₀]
      · have hj_lt_k : j < k := by omega
        obtain ⟨u, hu⟩ := hstep₀ j hj1 hj_lt_k
        refine ⟨u, ?_⟩
        have hne1 : j ≠ k + 1 := by omega
        simp [seq, hne1, hjk, hu]
    · intro j hj1 hj2
      by_cases hjk1 : j = k + 1
      · subst hjk1
        simpa [seq] using hG
      · have hj_le_k : j ≤ k := by omega
        simpa [seq, hjk1] using hpack₀ j hj1 hj_le_k

/-- **Theorem 2.8 of Gruslys–Letzter (`thm:n-four`; Companion Paper `arXiv:2008.05313`)**:
Every graph `H : SimpleGraph (Fin n)` on $n \ge 7$ vertices with at least $\binom{n}{2} - (n - 4)$
edges admits a fractional triangle decomposition ($3 \nu^*(H) = |E(H)|$). -/
theorem thm_n_four :
    ∀ {n : ℕ}, 7 ≤ n → ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      n.choose 2 - (n - 4) ≤ H.edgeFinset.card →
        3 * nuStar H = (H.edgeFinset.card : ℝ) :=
  @thm_n_four_proved

/-- **Lemma 2.10 of Gruslys–Letzter (`lem:computer`, `arXiv:2008.05311` Section 3)**:
Along any nested vertex-deletion chain `seq` up to $n = 22$ with $\operatorname{pack}(\mathrm{seq}\, j)
\le j(j - 1) / 4$ for all $2 \le j \le 22$, either `seq 17` belongs to $\mathcal{C}_{17}$
(`IsInPentagonFamily17 (seq 17)`) or one of `(seq 22)` and `(seq 22)ᶜ` is `2`-close to bipartite. -/
theorem lem_computer :
    ∀ (seq : (j : ℕ) → SimpleGraph (Fin j)),
      (∀ j : ℕ, 2 ≤ j → j < 22 → ∃ u : Fin (j + 1), seq j = deleteVertex (seq (j + 1)) u) →
      (∀ j : ℕ, 2 ≤ j → j ≤ 22 → fpack (seq j) ≤ (j : ℝ) * ((j : ℝ) - 1) / 4) →
        IsInPentagonFamily17 (seq 17) ∨
        (@IsCloseToBipartite (Fin 22) _ _ (seq 22) (Classical.decRel _) 2) ∨
        (@IsCloseToBipartite (Fin 22) _ _ (seq 22)ᶜ (Classical.decRel _) 2) :=
  lem_computer_proved

/-- **Lemma 2.7 of Gruslys–Letzter (`lem:almost-bip-step`, `arXiv:2008.05311` Section 4)**:
For $n \ge 22$, if `G : SimpleGraph (Fin (n + 1))` satisfies $\operatorname{pack}(G) \le n(n + 1)/4$
and for some vertex `u`, $H = G \setminus \{u\}$ satisfies $\operatorname{pack}(H) \le n(n - 1)/4$
and $Hᶜ$ is $(n / 8)$-close to bipartite, then $Gᶜ$ is $((n + 1) / 8)$-close to bipartite.
Instantiated directly (`0` local `sorry`s) from `lem_almost_bip_step_of_n_four` in
`Erdos76/AlmostBipartite.lean`. -/
theorem lem_almost_bip_step :
    ∀ {n : ℕ}, 22 ≤ n → ∀ (G : SimpleGraph (Fin (n + 1))) (u : Fin (n + 1)),
      fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4 →
      fpack (deleteVertex G u) ≤ (n : ℝ) * ((n : ℝ) - 1) / 4 →
      (@IsCloseToBipartite (Fin n) _ _ (deleteVertex G u)ᶜ (Classical.decRel _) ((n : ℝ) / 8)) →
      (@IsCloseToBipartite (Fin (n + 1)) _ _ Gᶜ (Classical.decRel _) (((n : ℝ) + 1) / 8)) :=
  lem_almost_bip_step_of_n_four (@thm_n_four)

/-- Symmetric red-class version of `lem_almost_bip_step`, proved unconditionally (`0` local `sorry`s)
from `lem_almost_bip_step`, `fpack_compl`, and `deleteVertex_compl`! -/
theorem lem_almost_bip_step_red {n : ℕ} (hn : 22 ≤ n)
    (G : SimpleGraph (Fin (n + 1))) (u : Fin (n + 1))
    (hG : fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4)
    (hH : fpack (deleteVertex G u) ≤ (n : ℝ) * ((n : ℝ) - 1) / 4)
    (hbip : @IsCloseToBipartite (Fin n) _ _ (deleteVertex G u) (Classical.decRel _) ((n : ℝ) / 8)) :
    @IsCloseToBipartite (Fin (n + 1)) _ _ G (Classical.decRel _) (((n : ℝ) + 1) / 8) := by
  have hG_c : fpack Gᶜ ≤ (n : ℝ) * ((n : ℝ) + 1) / 4 := by rwa [fpack_compl]
  have hH_c : fpack (deleteVertex Gᶜ u) ≤ (n : ℝ) * ((n : ℝ) - 1) / 4 := by
    rwa [deleteVertex_compl, fpack_compl]
  have hbip_c :
      @IsCloseToBipartite (Fin n) _ _ (deleteVertex Gᶜ u)ᶜ (Classical.decRel _) ((n : ℝ) / 8) := by
    have hEq : (deleteVertex Gᶜ u)ᶜ = deleteVertex G u := by
      rw [deleteVertex_compl, compl_compl]
    convert hbip using 2
  have hout := lem_almost_bip_step hn Gᶜ u hG_c hH_c hbip_c
  convert hout using 2
  exact (compl_compl G).symm

/-- **Theorem 2.6 of Gruslys–Letzter (`thm:frac-main-almost-extremal`, `arXiv:2008.05311` L278–L280,
Confirming Tyomkyn's Conjecture)**:
For every $n \ge 26$ and every red-blue coloring `G : SimpleGraph (Fin n)` of $K_n$ satisfying
$\operatorname{pack}(G) \le n(n - 1) / 4$, one of `G` and `Gᶜ` is $(n / 8)$-close to bipartite.

Proved completely (`0` local `sorry`s!) from `exists_low_fpack_chain`, `lem_computer`,
`lem_pentagon` (`Erdos76/Pentagon.lean`, `0` `sorry`s!), and `lem_almost_bip_step`. -/
theorem thm_frac_main_almost_extremal {n : ℕ} (hn : 26 ≤ n)
    (G : SimpleGraph (Fin n)) [inst : DecidableRel G.Adj]
    (hG : fpack G ≤ (n : ℝ) * ((n : ℝ) - 1) / 4) :
    IsCloseToBipartite G ((n : ℝ) / 8) ∨ IsCloseToBipartite Gᶜ ((n : ℝ) / 8) := by
  obtain ⟨seq, htop, hstep, hpack⟩ := exists_low_fpack_chain (by omega) G hG
  have hcomp := lem_computer seq
    (fun j hj1 hj2 ↦ hstep j hj1 (by omega))
    (fun j hj1 hj2 ↦ hpack j hj1 (by omega))
  have hnotPent : ¬ IsInPentagonFamily17 (seq 17) :=
    lem_pentagon seq
      (fun j hj1 hj2 ↦ hstep j (by omega) (by omega))
      (fun j hj1 hj2 ↦ hpack j (by omega) (by omega))
  rcases hcomp with hpent | hred22 | hblue22
  · exact False.elim (hnotPent hpent)
  · have hbase : @IsCloseToBipartite (Fin 22) _ _ (seq 22) (Classical.decRel _) ((22 : ℝ) / 8) := by
      obtain ⟨X, hX⟩ := hred22
      exact ⟨X, hX.trans (by norm_num)⟩
    have hind : ∀ j : ℕ, 22 ≤ j → j ≤ n →
        @IsCloseToBipartite (Fin j) _ _ (seq j) (Classical.decRel _) ((j : ℝ) / 8) := by
      intro j hj22
      induction j, hj22 using Nat.le_induction with
      | base =>
        intro _
        simpa using hbase
      | succ m hm ihm =>
        intro hmn
        obtain ⟨u, hu⟩ := hstep m (by omega) (by omega)
        have hpack_m1 : fpack (seq (m + 1)) ≤ (m : ℝ) * ((m : ℝ) + 1) / 4 := by
          have h := hpack (m + 1) (by omega) hmn
          push_cast at h
          linarith
        have hpack_m : fpack (deleteVertex (seq (m + 1)) u) ≤ (m : ℝ) * ((m : ℝ) - 1) / 4 := by
          rw [← hu]
          exact hpack m (by omega) (by omega)
        have hbip_m :
            @IsCloseToBipartite (Fin m) _ _ (deleteVertex (seq (m + 1)) u) (Classical.decRel _)
              ((m : ℝ) / 8) := by
          rw [← hu]
          exact ihm (by omega)
        have hstep_out := lem_almost_bip_step_red hm (seq (m + 1)) u hpack_m1 hpack_m hbip_m
        simpa [Nat.cast_add, Nat.cast_one] using hstep_out
    have hfinal := hind n (by omega) le_rfl
    rw [htop] at hfinal
    left
    rwa [Subsingleton.elim (Classical.decRel G.Adj) inst] at hfinal
  · have hbase :
        @IsCloseToBipartite (Fin 22) _ _ (seq 22)ᶜ (Classical.decRel _) ((22 : ℝ) / 8) := by
      obtain ⟨X, hX⟩ := hblue22
      exact ⟨X, hX.trans (by norm_num)⟩
    have hind : ∀ j : ℕ, 22 ≤ j → j ≤ n →
        @IsCloseToBipartite (Fin j) _ _ (seq j)ᶜ (Classical.decRel _) ((j : ℝ) / 8) := by
      intro j hj22
      induction j, hj22 using Nat.le_induction with
      | base =>
        intro _
        simpa using hbase
      | succ m hm ihm =>
        intro hmn
        obtain ⟨u, hu⟩ := hstep m (by omega) (by omega)
        have hpack_m1 : fpack (seq (m + 1)) ≤ (m : ℝ) * ((m : ℝ) + 1) / 4 := by
          have h := hpack (m + 1) (by omega) hmn
          push_cast at h
          linarith
        have hpack_m : fpack (deleteVertex (seq (m + 1)) u) ≤ (m : ℝ) * ((m : ℝ) - 1) / 4 := by
          rw [← hu]
          exact hpack m (by omega) (by omega)
        have hbip_m :
            @IsCloseToBipartite (Fin m) _ _ (deleteVertex (seq (m + 1)) u)ᶜ (Classical.decRel _)
              ((m : ℝ) / 8) := by
          rw [← hu]
          exact ihm (by omega)
        have hstep_out := lem_almost_bip_step hm (seq (m + 1)) u hpack_m1 hpack_m hbip_m
        simpa [Nat.cast_add, Nat.cast_one] using hstep_out
    have hfinal := hind n (by omega) le_rfl
    rw [htop] at hfinal
    right
    rwa [Subsingleton.elim (Classical.decRel Gᶜ.Adj) inferInstance] at hfinal

/-- **Section 6 Almost-Bipartite Extremal Lower Bound (`arXiv:2008.05311` L725–L734)**:
Combining `prop:min-four-applicable`, `prop:cover-k-triangles`, and `thm_n_four`, if $n \ge 22$,
$\operatorname{pack}(G) \le n(n - 1)/4$, and $Gᶜ$ is $(n / 8)$-close to bipartite, then covering the
$k \le n/8$ intra-part blue edges by blue cross triangles $\mathcal{T}_B$ and fractionally
decomposing the red parts $G[X_1], G[X_2]$ gives $\operatorname{pack}(G) \ge \lfloor (n - 1)^2 / 4 \rfloor$.
Instantiated directly (`0` local `sorry`s) from `prop_almost_bip_extremal_bound_of_n_four` in
`Erdos76/AlmostBipartite.lean`. -/
theorem prop_almost_bip_extremal_bound :
    ∀ {n : ℕ}, 22 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      fpack G ≤ (n : ℝ) * ((n : ℝ) - 1) / 4 →
      IsCloseToBipartite Gᶜ ((n : ℝ) / 8) →
      (((n - 1) ^ 2 / 4 : ℕ) : ℝ) ≤ fpack G :=
  prop_almost_bip_extremal_bound_of_n_four (@thm_n_four)

/-- **Theorem 2.4 Lower Bound of Gruslys–Letzter (`thm:frac-main-extremal`, `arXiv:2008.05311` L243–L245)**:
For every $n \ge 26$ and every red-blue coloring `G : SimpleGraph (Fin n)` of $K_n$,
$$\operatorname{pack}(G) \ge \left\lfloor \frac{(n - 1)^2}{4} \right\rfloor.$$

Proved completely (`0` local `sorry`s!) from `thm_frac_main_almost_extremal` and
`prop_almost_bip_extremal_bound`. Together with our unconditionally proved
`fpack_balancedBipartiteGraph_eq` in `UpperBound.lean`, this shows $\min_G \operatorname{pack}(G) =
\lfloor (n - 1)^2 / 4 \rfloor$ for all $n \ge 26$. -/
theorem thm_frac_main_extremal_lower {n : ℕ} (hn : 26 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (((n - 1) ^ 2 / 4 : ℕ) : ℝ) ≤ fpack G := by
  by_cases hhigh : (n : ℝ) * ((n : ℝ) - 1) / 4 < fpack G
  · have hfloor : (((n - 1) ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 4 := by
      have hnat : 4 * ((n - 1) ^ 2 / 4) ≤ (n - 1) ^ 2 := Nat.mul_div_le _ 4
      have hcast : ((4 * ((n - 1) ^ 2 / 4) : ℕ) : ℝ) ≤ (((n - 1) ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      push_cast at hcast
      have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    linarith
  · have hlow : fpack G ≤ (n : ℝ) * ((n : ℝ) - 1) / 4 := le_of_not_gt hhigh
    rcases thm_frac_main_almost_extremal hn G hlow with hred | hblue
    · rw [← fpack_compl G]
      have hlow_c : fpack Gᶜ ≤ (n : ℝ) * ((n : ℝ) - 1) / 4 := by rwa [fpack_compl]
      have hbip_cc : IsCloseToBipartite (Gᶜ)ᶜ ((n : ℝ) / 8) := by
        have hEq : (Gᶜ)ᶜ = G := compl_compl G
        convert hred using 2
      exact prop_almost_bip_extremal_bound (by omega) Gᶜ hlow_c hbip_cc
    · exact prop_almost_bip_extremal_bound (by omega) G hlow hblue

end CriticalPathSynthesis

end Erdos76
