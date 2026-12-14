import Mathlib

namespace PM411Small
open Finset

def Cand (skip23 : Bool) (q : ℕ) : Prop :=
  q.Prime ∧ q ≠ 37 ∧ (skip23 = true → q ≠ 23)

def Block (c : Bool) (m a b k : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card = k → (∀ q ∈ S, Cand c q ∧ m ≤ q) →
    a * (∏ q ∈ S, (q-1)) ≠ b * (∏ q ∈ S, q) + 2

def Gap (c : Bool) (m n : ℕ) : Prop :=
  ∀ q, Cand c q → m < q → n ≤ q

/-- Compare every factor with the factor at the lower endpoint. -/
theorem cutoff {c : Bool} {m a b k : ℕ}
    (h : b * m^k + 2 < a * (m-1)^k) : Block c m a b k := by
  intro S hk hs he
  let P := ∏ q ∈ S, q
  let L := ∏ q ∈ S, (q-1)
  have hp : 0 < P := prod_pos fun q hq => (hs q hq).1.1.pos
  have hmp : m^k ≤ P := by
    rw [← hk, ← prod_const]
    exact prod_le_prod (fun q hq => (hs q hq).2)
  have hfac : P * (m-1)^k ≤ L * m^k := by
    rw [← hk, ← prod_const, ← prod_const]
    dsimp only [P, L]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod (fun q hq => ?_)
    have hmq := (hs q hq).2
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_one, Nat.one_mul]
    omega
  change a * L = b * P + 2 at he
  have hbad : a * L * m^k < a * L * m^k := calc
    a * L * m^k = (b * P + 2) * m^k := by rw [he]
    _ = b * m^k * P + 2 * m^k := by ring
    _ ≤ b * m^k * P + 2 * P := Nat.add_le_add_left (Nat.mul_le_mul_left _ hmp) _
    _ = (b * m^k + 2) * P := by ring
    _ < a * (m-1)^k * P := Nat.mul_lt_mul_of_pos_right h hp
    _ = a * (P * (m-1)^k) := by ring
    _ ≤ a * (L * m^k) := Nat.mul_le_mul_left _ hfac
    _ = a * L * m^k := by ring
  exact (lt_irrefl _) hbad

theorem excess {c : Bool} {m a b k : ℕ}
    (h : a ≤ b) : Block c m a b k := by
  intro S _ _ he
  have h' : a * (∏ q ∈ S, (q-1)) ≤ b * (∏ q ∈ S, q) :=
    Nat.mul_le_mul h (prod_le_prod fun q _ => Nat.sub_le _ _)
  omega

/-- With one prime left, its value is forced by a linear equation. -/
theorem last {c : Bool} {m a b : ℕ}
    (h : ¬ (a-b) ∣ a+2) : Block c m a b 1 := by
  intro S hs _ he
  obtain ⟨x, rfl⟩ := card_eq_one.mp hs
  simp only [prod_singleton] at he
  apply h
  refine ⟨x, ?_⟩
  rw [Nat.sub_mul]
  rw [Nat.mul_sub, Nat.mul_one] at he
  omega

theorem step {c : Bool} {m n a b k : ℕ} (gap : Gap c m n)
    (take : Block c n (a*(m-1)) (b*m) k)
    (skip : Block c n a b (k+1)) : Block c m a b (k+1) := by
  intro S hs hq he
  by_cases hm : m ∈ S
  · have hcard : (S.erase m).card = k := by rw [card_erase_of_mem hm, hs]; omega
    apply take (S.erase m) hcard
    · intro q hq'
      obtain ⟨hne, hqS⟩ := mem_erase.mp hq'
      exact ⟨(hq q hqS).1, gap q (hq q hqS).1 (lt_of_le_of_ne (hq q hqS).2 hne.symm)⟩
    · rw [mul_assoc, mul_assoc, mul_prod_erase S (fun q : ℕ => q-1) hm,
          mul_prod_erase S (fun q : ℕ => q) hm]
      exact he
  · apply skip S hs _ he
    intro q hq'
    obtain ⟨hp, hle⟩ := hq q hq'
    exact ⟨hp, gap q hp (lt_of_le_of_ne hle fun e => hm (e ▸ hq'))⟩

theorem g13 {c : Bool} : Gap c 13 17 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g17 {c : Bool} : Gap c 17 19 := by
  intro q hp hq
  by_contra! h
  interval_cases q
  norm_num [Cand] at hp

theorem g19s : Gap true 19 29 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g19 : Gap false 19 23 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g23 {c : Bool} : Gap c 23 29 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g29 {c : Bool} : Gap c 29 31 := by
  intro q hp hq
  by_contra! h
  interval_cases q
  norm_num [Cand] at hp

theorem g31 {c : Bool} : Gap c 31 41 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g41 {c : Bool} : Gap c 41 43 := by
  intro q hp hq
  by_contra! h
  interval_cases q
  norm_num [Cand] at hp

theorem g43 {c : Bool} : Gap c 43 47 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g47 {c : Bool} : Gap c 47 53 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g53 {c : Bool} : Gap c 53 59 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g59 {c : Bool} : Gap c 59 61 := by
  intro q hp hq
  by_contra! h
  interval_cases q
  norm_num [Cand] at hp

theorem g61 {c : Bool} : Gap c 61 67 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g67 {c : Bool} : Gap c 67 71 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g71 {c : Bool} : Gap c 71 73 := by
  intro q hp hq
  by_contra! h
  interval_cases q
  norm_num [Cand] at hp

theorem g73 {c : Bool} : Gap c 73 79 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g79 {c : Bool} : Gap c 79 83 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g83 {c : Bool} : Gap c 83 89 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g89 {c : Bool} : Gap c 89 97 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem g97 {c : Bool} : Gap c 97 101 := by
  intro q hp hq
  by_contra! h
  interval_cases q <;> norm_num [Cand] at hp

theorem case_11_13_17_19_29_31 : Block true 41 3135283200 3072769414 2 :=
  step g41 (excess (by decide)) (
  step g43 (excess (by decide)) (
  step g47 (excess (by decide)) (
  step g53 (last (by decide)) (
  step g59 (last (by decide)) (
  step g61 (last (by decide)) (
  step g67 (last (by decide)) (
  step g71 (last (by decide)) (
  step g73 (last (by decide)) (
  step g79 (last (by decide)) (
  step g83 (last (by decide)) (
  step g89 (last (by decide)) (
  step g97 (last (by decide)) (cutoff (by decide))))))))))))))

theorem case_11_13_17_19_29_41 : Block true 43 4180377600 4063985354 2 :=
  step g43 (last (by decide)) (
  step g47 (last (by decide)) (
  step g53 (last (by decide)) (
  step g59 (last (by decide)) (
  step g61 (last (by decide)) (
  step g67 (last (by decide)) (
  step g71 (last (by decide)) (cutoff (by decide))))))))

theorem case_11_13_17_19_29_43 : Block true 47 4389396480 4262228542 2 :=
  step g47 (last (by decide)) (
  step g53 (last (by decide)) (
  step g59 (last (by decide)) (
  step g61 (last (by decide)) (
  step g67 (last (by decide)) (cutoff (by decide))))))

theorem case_11_13_17_19_29_47 : Block true 53 4807434240 4658714918 2 :=
  step g53 (last (by decide)) (
  step g59 (last (by decide)) (
  step g61 (last (by decide)) (cutoff (by decide))))

theorem case_11_13_17_19_29_53 : Block true 59 5434490880 5253444482 2 :=
  step g59 (last (by decide)) (cutoff (by decide))

theorem case_11_13_17_19_29 : Block true 31 104509440 99121594 3 :=
  step g31 case_11_13_17_19_29_31 (
  step g41 case_11_13_17_19_29_41 (
  step g43 case_11_13_17_19_29_43 (
  step g47 case_11_13_17_19_29_47 (
  step g53 case_11_13_17_19_29_53 (cutoff (by decide))))))

theorem case_11_13_17_19_31_41 : Block true 43 4478976000 4344260206 2 :=
  step g43 (last (by decide)) (
  step g47 (last (by decide)) (
  step g53 (last (by decide)) (
  step g59 (last (by decide)) (
  step g61 (last (by decide)) (cutoff (by decide))))))

theorem case_11_13_17_19_31_43 : Block true 47 4702924800 4556175338 2 :=
  step g47 (last (by decide)) (
  step g53 (last (by decide)) (
  step g59 (last (by decide)) (
  step g61 (last (by decide)) (cutoff (by decide)))))

theorem case_11_13_17_19_31_47 : Block true 53 5150822400 4980005602 2 :=
  step g53 (last (by decide)) (
  step g59 (last (by decide)) (cutoff (by decide)))

theorem case_11_13_17_19_31 : Block true 41 111974400 105957566 3 :=
  step g41 case_11_13_17_19_31_41 (
  step g43 case_11_13_17_19_31_43 (
  step g47 case_11_13_17_19_31_47 (
  step g53 (cutoff (by decide)) (cutoff (by decide)))))

theorem case_11_13_17_19_41_43 : Block true 47 6270566400 6025909318 2 :=
  step g47 (last (by decide)) (cutoff (by decide))

theorem case_11_13_17_19_41 : Block true 43 149299200 140137426 3 :=
  step g43 case_11_13_17_19_41_43 (
  step g47 (cutoff (by decide)) (cutoff (by decide)))

theorem case_11_13_17_19_43 : Block true 47 156764160 146973398 3 :=
  step g47 (cutoff (by decide)) (cutoff (by decide))

theorem case_11_13_17_19 : Block true 29 3732480 3417986 4 :=
  step g29 case_11_13_17_19_29 (
  step g31 case_11_13_17_19_31 (
  step g41 case_11_13_17_19_41 (
  step g43 case_11_13_17_19_43 (cutoff (by decide)))))

theorem case_11_13_17_29 : Block true 31 5806080 5216926 4 :=
  step g31 (cutoff (by decide)) (cutoff (by decide))

theorem case_11_13_17 : Block true 19 207360 179894 5 :=
  step g19s case_11_13_17_19 (
  step g29 case_11_13_17_29 (
  step g31 (cutoff (by decide)) (cutoff (by decide))))

theorem case_11_13_19_29 : Block true 31 6531840 5830682 4 :=
  step g31 (cutoff (by decide)) (cutoff (by decide))

theorem case_11_13_19 : Block true 29 233280 201058 5 :=
  step g29 case_11_13_19_29 (
  step g31 (cutoff (by decide)) (cutoff (by decide)))

theorem case_11_13 : Block true 17 12960 10582 6 :=
  step g17 case_11_13_17 (
  step g19s case_11_13_19 (
  step g29 (cutoff (by decide)) (cutoff (by decide))))

theorem case_11_17_19 : Block true 29 311040 262922 5 :=
  step g29 (cutoff (by decide)) (cutoff (by decide))

theorem case_11_17 : Block true 19 17280 13838 6 :=
  step g19s case_11_17_19 (cutoff (by decide))

theorem with11 : Block true 13 1080 814 7 :=
  step g13 case_11_13 (
  step g17 case_11_17 (
  step g19s (cutoff (by decide)) (cutoff (by decide))))

theorem case_13_17_19_23 : Block false 29 8211456 7146698 4 :=
  step g29 (cutoff (by decide)) (cutoff (by decide))

theorem case_13_17_19 : Block false 23 373248 310726 5 :=
  step g23 case_13_17_19_23 (cutoff (by decide))

theorem case_13_17 : Block false 19 20736 16354 6 :=
  step g19 case_13_17_19 (
  step g23 (cutoff (by decide)) (cutoff (by decide)))

theorem case_13_19 : Block false 23 23328 18278 6 :=
  step g23 (cutoff (by decide)) (cutoff (by decide))

theorem case_13 : Block false 17 1296 962 7 :=
  step g17 case_13_17 (
  step g19 case_13_19 (
  step g23 (cutoff (by decide)) (cutoff (by decide))))

theorem case_17_19 : Block false 23 31104 23902 6 :=
  step g23 (cutoff (by decide)) (cutoff (by decide))

theorem case_17 : Block false 19 1728 1258 7 :=
  step g19 case_17_19 (cutoff (by decide))

theorem without11 : Block false 13 108 74 8 :=
  step g13 case_13 (
  step g17 case_17 (
  step g19 (cutoff (by decide)) (cutoff (by decide))))


/-- The totient equation itself is already impossible for these nine primes. -/
theorem no_nine {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q)
    (hd : ∀ q ∈ S, ∀ r ∈ S, ¬q ∣ r-1)
    (he : 3 * (∏ q ∈ S, (q-1)) = 2 * ((∏ q ∈ S, q) + 1))
    (h5 : 5 ∉ S) (h7 : 7 ∉ S) (h37 : 37 ∈ S) (h9 : S.card = 9) : False := by
  have low : ∀ q ∈ S, q ≠ 11 → 13 ≤ q := by
    intro q hq h11
    obtain ⟨hq', hq5⟩ := hp q hq
    have ne5 : q ≠ 5 := fun e => h5 (e ▸ hq)
    have ne7 : q ≠ 7 := fun e => h7 (e ▸ hq)
    by_contra! h
    have hc : q.Prime ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 11 := ⟨hq', ne5, ne7, h11⟩
    interval_cases q <;> norm_num at hc
  have hs : (S.erase 37).card = 8 := by rw [card_erase_of_mem h37, h9]
  have he' : 108 * (∏ q ∈ S.erase 37, (q-1)) = 74 * (∏ q ∈ S.erase 37, q) + 2 := by
    rw [← mul_prod_erase S (fun q : ℕ => q-1) h37,
        ← mul_prod_erase S (fun q : ℕ => q) h37, Nat.mul_add,
        ← mul_assoc, ← mul_assoc] at he
    exact he
  by_cases h11 : 11 ∈ S
  · have hm : 11 ∈ S.erase 37 := mem_erase.mpr ⟨by decide, h11⟩
    apply with11 ((S.erase 37).erase 11)
    · rw [card_erase_of_mem hm, hs]
    · intro q hq
      obtain ⟨hne, hq'⟩ := mem_erase.mp hq
      obtain ⟨h37', hqS⟩ := mem_erase.mp hq'
      refine ⟨⟨(hp _ hqS).1, h37', fun _ e => ?_⟩, low _ hqS hne⟩
      subst q
      exact hd _ h11 _ hqS (by decide)
    · rw [← mul_prod_erase _ (fun q : ℕ => q-1) hm,
          ← mul_prod_erase _ (fun q : ℕ => q) hm, ← mul_assoc, ← mul_assoc] at he'
      exact he'
  · apply without11 (S.erase 37) hs _ he'
    intro q hq
    obtain ⟨hne, hqS⟩ := mem_erase.mp hq
    exact ⟨⟨(hp _ hqS).1, hne, by simp⟩, low _ hqS fun e => h11 (e ▸ hqS)⟩

end PM411Small

theorem main_result (S : Finset ℕ) (hc : S.card = 9)
    (hp : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    (hs : ¬(5 ∈ S) ∧ ¬(7 ∈ S) ∧ 37 ∈ S ∧ ¬(1297 ∈ S)) :
    3 * (∏ p ∈ S, (p-1)) ≠ 2 * ((∏ p ∈ S, p) + 1) := by
  intro he
  have hd : ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q-1 := by
    intro p hpS q hqS h
    have hp' := hp p hpS
    have hprod : p ∣ ∏ r ∈ S, (r-1) :=
      dvd_trans h (Finset.dvd_prod_of_mem (fun r : ℕ => r-1) hqS)
    have hfull : p ∣ 2 * ((∏ r ∈ S, r) + 1) := by
      rw [← he]
      exact dvd_mul_of_dvd_right hprod _
    rcases hp'.1.dvd_mul.mp hfull with htwo | hsum
    · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      omega
    · have hm : p ∣ ∏ r ∈ S, r := Finset.dvd_prod_of_mem (fun r : ℕ => r) hpS
      have h1 : p ∣ 1 := (Nat.dvd_add_right hm).mp hsum
      have := Nat.le_of_dvd Nat.one_pos h1
      omega
  exact PM411Small.no_nine hp hd he hs.1 hs.2.1 hs.2.2.1 hc

#print axioms main_result
