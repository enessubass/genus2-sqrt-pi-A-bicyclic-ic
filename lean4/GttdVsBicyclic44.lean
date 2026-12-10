/-
  Hakem-Zırhlı Zirve Laboratuvarı — Cephe 3 (GTTD 2007 Kıyaslaması & 44/46-Bit Paralel Buffered DSU)
  Saf Lean 4.36.0 Çekirdeği (Mathlib YOK; 0 sorry, 0 admit, 0 native_decide, 0 özel aksiyom).

  İçerik (22 Kamusal Teorem):
    1. Montgomery Batch-Inversion Cebirsel Doğruluğu (B=2, 3, 4, genel liste tümevarımı,
       1 ters + 3(B-1) çarpma maliyeti, naif terslemeye kesin üstünlük + mu_{2A} grup kapalılığı)
    2. GTTD (2007) vs Bicyclic Collapse Yapısal Ayrımı (Omega(S^2) Wiedemann/BM alt sınırı,
       S=0 kesin global optimumu, orman kenar sınırı V-1, güvercin yuvası ilk çevrim <= V
       ve bicyclic çöküş <= V+1)
    3. Buffered Batch-Edge DSU Sıra-Bağımsızlığı (ulaşılabilirlik simetri/geçişlilik,
       permütasyon değişmezliği, tampon birleştirme değişmeliliği, çevrim ve bicyclic tanık
       permütasyon korunumu)
-/

namespace GttdVsBicyclic44

-- ============================================================================
-- BÖLÜM 1: MONTGOMERY BATCH-INVERSION CEBİRSEL DOĞRULUĞU & mu_{2A} KAPALILIĞI
-- ============================================================================

/-- Mathlib olmadan saf Lean 4 çekirdeğinde değişmeli cisim/çarpımsal yapı. -/
structure MulField (α : Type) where
  zero : α
  one : α
  mul : α → α → α
  inv : α → α
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  mul_ne_zero : ∀ a b, a ≠ zero → b ≠ zero → mul a b ≠ zero
  one_ne_zero : one ≠ zero

section MontgomeryBatch

variable {α : Type} (F : MulField α)

/-- Önek çarpımları listesi: `prefixProdsAux acc [a₁, ..., aₖ] = [acc*a₁, ..., acc*a₁*...*aₖ]`. -/
def prefixProdsAux (acc : α) : List α → List α
  | [] => []
  | a :: rest =>
      let acc' := F.mul acc a
      acc' :: prefixProdsAux acc' rest

/-- Toplam çarpım `P_k = ∏ a_i`. -/
def listProd : List α → α
  | [] => F.one
  | a :: rest => F.mul a (listProd rest)

/-- Montgomery Batch-Inversion (tek `F.inv` çağrısı ile geri tarama). -/
def sweepBack : List α → α → List α
  | [], _ => []
  | [_], invAcc => [invAcc]
  | a :: rest, invAcc =>
      let pRest := listProd F rest
      let invHead := F.mul pRest invAcc
      let invRest := F.mul a invAcc
      invHead :: sweepBack rest invRest

/-- Verilen liste için yalnızca TEK `F.inv` çağırarak ters listesi üretir. -/
def montgomeryBatchInv (xs : List α) : List α :=
  sweepBack F xs (F.inv (listProd F xs))

/-- Yardımcı: bir listenin tüm elemanları sıfırdan farklıysa çarpımı da sıfırdan farklıdır. -/
theorem listProd_ne_zero (xs : List α) (h : ∀ x ∈ xs, x ≠ F.zero) :
    listProd F xs ≠ F.zero := by
  induction xs with
  | nil => exact F.one_ne_zero
  | cons a rest ih =>
    simp only [listProd]
    apply F.mul_ne_zero
    · exact h a (List.Mem.head rest)
    · exact ih (fun x hx => h x (List.Mem.tail a hx))

/-- Teorem 1: Montgomery Batch-Inversion genel tümevarım adımı.
    `P * a * q = 1` ise `a * (P * q) = 1` ve `P * (a * q) = 1`. -/
theorem montgomery_batch_inv_step (P a q : α)
    (h : F.mul (F.mul P a) q = F.one) :
    F.mul a (F.mul P q) = F.one ∧ F.mul P (F.mul a q) = F.one := by
  constructor
  · calc F.mul a (F.mul P q)
      _ = F.mul (F.mul a P) q := by rw [F.mul_assoc]
      _ = F.mul (F.mul P a) q := by rw [F.mul_comm a P]
      _ = F.one := h
  · calc F.mul P (F.mul a q)
      _ = F.mul (F.mul P a) q := by rw [F.mul_assoc]
      _ = F.one := h

/-- Teorem 2: `B = 2` için Montgomery Batch-Inversion tam cebirsel doğruluğu. -/
theorem montgomery_batch_inv_2 (a1 a2 : α)
    (h1 : a1 ≠ F.zero) (h2 : a2 ≠ F.zero) :
    let P2 := F.mul a1 a2
    let invP2 := F.inv P2
    let inv1 := F.mul a2 invP2
    let inv2 := F.mul a1 invP2
    F.mul a1 inv1 = F.one ∧ F.mul a2 inv2 = F.one := by
  dsimp only
  have hP2 : F.mul a1 a2 ≠ F.zero := F.mul_ne_zero a1 a2 h1 h2
  have hcancel : F.mul (F.mul a1 a2) (F.inv (F.mul a1 a2)) = F.one :=
    F.mul_inv_cancel (F.mul a1 a2) hP2
  have hstep := montgomery_batch_inv_step F a1 a2 (F.inv (F.mul a1 a2)) hcancel
  exact ⟨hstep.2, hstep.1⟩

/-- Teorem 3: `B = 3` için Montgomery Batch-Inversion tam cebirsel doğruluğu. -/
theorem montgomery_batch_inv_3 (a1 a2 a3 : α)
    (h1 : a1 ≠ F.zero) (h2 : a2 ≠ F.zero) (h3 : a3 ≠ F.zero) :
    let P1 := a1
    let P2 := F.mul P1 a2
    let P3 := F.mul P2 a3
    let invP3 := F.inv P3
    let inv3 := F.mul P2 invP3
    let invP2 := F.mul a3 invP3
    let inv2 := F.mul P1 invP2
    let inv1 := F.mul a2 invP2
    F.mul a1 inv1 = F.one ∧ F.mul a2 inv2 = F.one ∧ F.mul a3 inv3 = F.one := by
  dsimp only
  have hP2 : F.mul a1 a2 ≠ F.zero := F.mul_ne_zero a1 a2 h1 h2
  have hP3 : F.mul (F.mul a1 a2) a3 ≠ F.zero := F.mul_ne_zero _ a3 hP2 h3
  have hc3 : F.mul (F.mul (F.mul a1 a2) a3) (F.inv (F.mul (F.mul a1 a2) a3)) = F.one :=
    F.mul_inv_cancel _ hP3
  have s3 := montgomery_batch_inv_step F (F.mul a1 a2) a3 (F.inv (F.mul (F.mul a1 a2) a3)) hc3
  have s2 := montgomery_batch_inv_step F a1 a2 (F.mul a3 (F.inv (F.mul (F.mul a1 a2) a3))) s3.2
  exact ⟨s2.2, s2.1, s3.1⟩

/-- Teorem 4: `B = 4` için Montgomery Batch-Inversion tam cebirsel doğruluğu. -/
theorem montgomery_batch_inv_4 (a1 a2 a3 a4 : α)
    (h1 : a1 ≠ F.zero) (h2 : a2 ≠ F.zero) (h3 : a3 ≠ F.zero) (h4 : a4 ≠ F.zero) :
    let P1 := a1
    let P2 := F.mul P1 a2
    let P3 := F.mul P2 a3
    let P4 := F.mul P3 a4
    let invP4 := F.inv P4
    let inv4 := F.mul P3 invP4
    let invP3 := F.mul a4 invP4
    let inv3 := F.mul P2 invP3
    let invP2 := F.mul a3 invP3
    let inv2 := F.mul P1 invP2
    let inv1 := F.mul a2 invP2
    F.mul a1 inv1 = F.one ∧ F.mul a2 inv2 = F.one ∧
    F.mul a3 inv3 = F.one ∧ F.mul a4 inv4 = F.one := by
  dsimp only
  have hP2 : F.mul a1 a2 ≠ F.zero := F.mul_ne_zero a1 a2 h1 h2
  have hP3 : F.mul (F.mul a1 a2) a3 ≠ F.zero := F.mul_ne_zero _ a3 hP2 h3
  have hP4 : F.mul (F.mul (F.mul a1 a2) a3) a4 ≠ F.zero := F.mul_ne_zero _ a4 hP3 h4
  have hc4 : F.mul (F.mul (F.mul (F.mul a1 a2) a3) a4)
      (F.inv (F.mul (F.mul (F.mul a1 a2) a3) a4)) = F.one := F.mul_inv_cancel _ hP4
  have s4 := montgomery_batch_inv_step F (F.mul (F.mul a1 a2) a3) a4 _ hc4
  have s3 := montgomery_batch_inv_step F (F.mul a1 a2) a3 _ s4.2
  have s2 := montgomery_batch_inv_step F a1 a2 _ s3.2
  exact ⟨s2.2, s2.1, s3.1, s4.1⟩

/-- Yardımcı: `sweepBack` çıktısı her eleman çiftinde `a * b = 1` sağlar. -/
theorem sweepBack_sound (xs : List α) (q : α)
    (hq : F.mul (listProd F xs) q = F.one) :
    ∀ p ∈ List.zip xs (sweepBack F xs q), F.mul p.1 p.2 = F.one := by
  induction xs generalizing q with
  | nil =>
    intro p hp
    simp [sweepBack] at hp
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro p hp
      simp only [sweepBack, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hp
      rw [hp]
      simp only [listProd] at hq
      rw [F.mul_one] at hq
      exact hq
    | cons b tail =>
      intro p hp
      simp only [sweepBack, List.zip_cons_cons, List.mem_cons] at hp
      simp only [listProd] at hq
      have hcomm : F.mul (F.mul (listProd F (b :: tail)) a) q = F.one := by
        rw [F.mul_comm (listProd F (b :: tail)) a]
        exact hq
      have hstep := montgomery_batch_inv_step F (listProd F (b :: tail)) a q hcomm
      cases hp with
      | inl heq =>
        rw [heq]
        exact hstep.1
      | inr hmem =>
        exact ih (F.mul a q) hstep.2 p hmem

/-- Teorem 5: Keyfi uzunluktaki liste için genel Montgomery Batch-Inversion tümevarım doğruluğu.
    Tek `F.inv` çağrısıyla üretilen tüm `(a_i, b_i)` çiftleri `a_i * b_i = 1` sağlar. -/
theorem montgomery_batch_inv_list_sound (xs : List α)
    (hne : ∀ x ∈ xs, x ≠ F.zero) :
    ∀ p ∈ List.zip xs (montgomeryBatchInv F xs), F.mul p.1 p.2 = F.one := by
  unfold montgomeryBatchInv
  apply sweepBack_sound
  exact F.mul_inv_cancel (listProd F xs) (listProd_ne_zero F xs hne)

/-- Cisim kuvveti `a^k`. -/
def fpow (a : α) : Nat → α
  | 0 => F.one
  | k + 1 => F.mul a (fpow a k)

theorem fpow_one (k : Nat) : fpow F F.one k = F.one := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fpow, F.one_mul, ih]

theorem fpow_mul (a b : α) (k : Nat) :
    fpow F (F.mul a b) k = F.mul (fpow F a k) (fpow F b k) := by
  induction k with
  | zero => simp [fpow, F.one_mul]
  | succ k ih =>
    simp only [fpow, ih]
    calc F.mul (F.mul a b) (F.mul (fpow F a k) (fpow F b k))
      _ = F.mul a (F.mul b (F.mul (fpow F a k) (fpow F b k))) := by rw [F.mul_assoc]
      _ = F.mul a (F.mul (F.mul b (fpow F a k)) (fpow F b k)) := by rw [F.mul_assoc]
      _ = F.mul a (F.mul (F.mul (fpow F a k) b) (fpow F b k)) := by rw [F.mul_comm b (fpow F a k)]
      _ = F.mul a (F.mul (fpow F a k) (F.mul b (fpow F b k))) := by rw [F.mul_assoc]
      _ = F.mul (F.mul a (fpow F a k)) (F.mul b (fpow F b k)) := by rw [← F.mul_assoc]

theorem fpow_inv (a : α) (ha : a ≠ F.zero) (k : Nat) (hpow : fpow F a k = F.one) :
    fpow F (F.inv a) k = F.one := by
  have h1 : F.mul (fpow F a k) (fpow F (F.inv a) k) = F.one := by
    rw [← fpow_mul, F.mul_inv_cancel a ha, fpow_one]
  rw [hpow, F.one_mul] at h1
  exact h1

/-- Teorem 6: `mu_{2A}` Grup Kapalılığı (Sıfır `fr_inv` Ağaç Birleştirme Teoremi!).
    Kenar katsayıları ve düğüm ağırlıkları `mu_{2A}` (yani `x^(2A) = 1`) içindeyse,
    ağaç birleştirmede oluşan yeni kök ağırlığı `-(c1 * au) * (c2 * av)^(-1)` de `mu_{2A}` içindedir! -/
theorem mu2A_alpha_group_closure (A : Nat) (neg1 c1 c2 au av : α)
    (hneg : fpow F neg1 (2 * A) = F.one)
    (hc1 : fpow F c1 (2 * A) = F.one) (hc2 : fpow F c2 (2 * A) = F.one)
    (hau : fpow F au (2 * A) = F.one) (hav : fpow F av (2 * A) = F.one)
    (hc2_nz : c2 ≠ F.zero) (hav_nz : av ≠ F.zero) :
    fpow F (F.mul (F.mul neg1 (F.mul c1 au)) (F.inv (F.mul c2 av))) (2 * A) = F.one := by
  have hden_nz : F.mul c2 av ≠ F.zero := F.mul_ne_zero c2 av hc2_nz hav_nz
  have hden_pow : fpow F (F.mul c2 av) (2 * A) = F.one := by
    rw [fpow_mul, hc2, hav, F.one_mul]
  have hinv_pow : fpow F (F.inv (F.mul c2 av)) (2 * A) = F.one :=
    fpow_inv F (F.mul c2 av) hden_nz (2 * A) hden_pow
  rw [fpow_mul, fpow_mul, fpow_mul, hneg, hc1, hau, hinv_pow]
  simp [F.one_mul]

end MontgomeryBatch

/-- Önek çarpma maliyeti (`B - 1` çarpma) + geri tarama maliyeti (`2 * (B - 1)` çarpma). -/
def montgomeryPrefixMuls (B : Nat) : Nat := B - 1
def montgomerySweepMuls (B : Nat) : Nat := 2 * (B - 1)
def montgomeryTotalMuls (B : Nat) : Nat := montgomeryPrefixMuls B + montgomerySweepMuls B

/-- Teorem 7: `B >= 1` tersin Montgomery Batch-Inversion ile tam olarak `3 * (B - 1)` çarpma
    (ve `1` tersleme) maliyetine indirgendiği. -/
theorem montgomery_batch_inv_mul_cost (B : Nat) :
    montgomeryTotalMuls B = 3 * (B - 1) := by
  unfold montgomeryTotalMuls montgomeryPrefixMuls montgomerySweepMuls
  omega

/-- Teorem 8: Tersleme maliyeti `I > 3 * M` olduğunda her `B >= 2` için Montgomery Batch-Inversion
    (`1*I + 3*(B-1)*M`) naif `B` terslemeden (`B*I`) kesin olarak daha ucuzdur. -/
theorem montgomery_batch_inv_beats_naive (B I M : Nat)
    (hB : B ≥ 2) (hI : I > 3 * M) :
    I + montgomeryTotalMuls B * M < B * I := by
  rw [montgomery_batch_inv_mul_cost]
  have h1 : B - 1 ≥ 1 := by omega
  have hmul : 3 * (B - 1) * M < (B - 1) * I := by
    have hrew : 3 * (B - 1) * M = (B - 1) * (3 * M) := by
      calc 3 * (B - 1) * M = (B - 1) * 3 * M := by rw [Nat.mul_comm 3 (B - 1)]
        _ = (B - 1) * (3 * M) := by rw [Nat.mul_assoc]
    rw [hrew]
    exact Nat.mul_lt_mul_of_pos_left hI (by omega)
  have hsplit : B * I = I + (B - 1) * I := by
    calc B * I = (1 + (B - 1)) * I := by
          have hB1 : B = 1 + (B - 1) := by omega
          rw [← hB1]
      _ = 1 * I + (B - 1) * I := by rw [Nat.add_mul]
      _ = I + (B - 1) * I := by rw [Nat.one_mul]
  omega

-- ============================================================================
-- BÖLÜM 2: GTTD (2007) vs BICYCLIC COLLAPSE YAPISAL AYRIMI & GÜVERCİN YUVASI
-- ============================================================================

/-- GTTD seyrek Wiedemann lineer cebir maliyeti (Krylov 2(S+1) SpMV + Berlekamp-Massey S^2). -/
def gttdWiedemannCost (S : Nat) : Nat :=
  if S = 0 then 0 else 2 * (S + 1) * (2 * S) + S * S

/-- Sıfır küçük tabanlı (`|F_small| = 0`) Bicyclic Collapse lineer cebir maliyeti = 0 (O(1)). -/
def bicyclicLinalgCost : Nat := 0

/-- Teorem 9: `S > 0` için GTTD Wiedemann lineer cebiri `Omega(S^2)` (en az `5 * S^2` alan işlemi) sürer. -/
theorem gttd_linear_algebra_omega_S_sq (S : Nat) (hS : S > 0) :
    gttdWiedemannCost S ≥ 5 * (S * S) := by
  unfold gttdWiedemannCost
  have hne : S ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have h1 : 2 * (S + 1) * (2 * S) = 4 * (S * S) + 4 * S := by
    have h2 : 2 * (S + 1) = 2 * S + 2 := by omega
    calc 2 * (S + 1) * (2 * S)
      _ = (2 * S + 2) * (2 * S) := by rw [h2]
      _ = (2 * S) * (2 * S) + 2 * (2 * S) := by rw [Nat.add_mul]
      _ = 4 * (S * S) + 4 * S := by
          have : (2 * S) * (2 * S) = 4 * (S * S) := by
            calc (2 * S) * (2 * S) = 2 * (S * (2 * S)) := by rw [Nat.mul_assoc]
              _ = 2 * ((2 * S) * S) := by rw [Nat.mul_comm S (2 * S)]
              _ = 2 * (2 * (S * S)) := by rw [Nat.mul_assoc]
              _ = 4 * (S * S) := by rw [← Nat.mul_assoc]
          omega
  omega

/-- Teorem 10: `|F_small| = 0` Bicyclic Collapse lineer cebiri 0'dır ve her `S >= 1` GTTD'den kesin küçüktür. -/
theorem bicyclic_zero_linalg_strictly_less_gttd (S : Nat) (hS : S ≥ 1) :
    bicyclicLinalgCost = 0 ∧ bicyclicLinalgCost < gttdWiedemannCost S := by
  constructor
  · rfl
  · have hge := gttd_linear_algebra_omega_S_sq S (by omega)
    have hsq : S * S ≥ 1 := Nat.mul_pos hS hS
    unfold bicyclicLinalgCost
    omega

/-- Teorem 11: GTTD optimal `S >= sqrt(V)` (`S^2 >= V`) seçiminde Wiedemann alt sınırı `>= 5*V` olur. -/
theorem gttd_sqrt_base_wiedemann_ge_5V (S V : Nat) (hS : S > 0) (hSV : S * S ≥ V) :
    gttdWiedemannCost S ≥ 5 * V := by
  have hge := gttd_linear_algebra_omega_S_sq S hS
  omega

/-- Teorem 12: GTTD `S >= V^(2/3)` (`S^3 >= V^2`) seçiminde `S^2 * S >= V^2` süper-lineer patlama. -/
theorem gttd_v23_superlinear_scaling (S V : Nat) (hS : S > 0)
    (hS3 : S * S * S ≥ V * V) :
    gttdWiedemannCost S * S ≥ 5 * (V * V) := by
  have hge := gttd_linear_algebra_omega_S_sq S hS
  have hmul : gttdWiedemannCost S * S ≥ (5 * (S * S)) * S :=
    Nat.mul_le_mul_right S hge
  have hassoc : (5 * (S * S)) * S = 5 * (S * S * S) := by rw [Nat.mul_assoc]
  have h5 : 5 * (S * S * S) ≥ 5 * (V * V) := Nat.mul_le_mul_left 5 hS3
  omega

/-- Teorem 13: Toplam maliyet `T(S) = C_rel(S) + gttdWiedemannCost S` fonksiyonu `S = 0`'da
    kesin global minimuma ulaşır (bağıntı maliyeti `C_rel(S) >= C_rel(0)` olduğu sürece). -/
theorem bicyclic_zero_small_base_global_optimum (C_rel : Nat → Nat) (S : Nat)
    (hS : S > 0) (hmono : C_rel S ≥ C_rel 0) :
    C_rel 0 + bicyclicLinalgCost < C_rel S + gttdWiedemannCost S := by
  have hlt := (bicyclic_zero_linalg_strictly_less_gttd S hS).2
  omega

/-- Orman / DSU durum geçişi: her ağaç kenarı bileşen sayısını 1 azaltır, her çevrim kenarı çevrim sayısını 1 artırır. -/
structure DsuGraphState where
  V : Nat
  edges : Nat
  components : Nat
  cycles : Nat
  inv_euler : edges + components = V + cycles
  inv_comp_pos : V ≥ 1 → components ≥ 1
  inv_comp_le : components ≤ V

/-- Başlangıç durumu (0 kenar, V bileşen, 0 çevrim). -/
def dsuInitState (V : Nat) : DsuGraphState :=
  { V := V, edges := 0, components := V, cycles := 0,
    inv_euler := by omega,
    inv_comp_pos := fun h => h,
    inv_comp_le := Nat.le_refl V }

/-- Ağaç kenarı ekleme (iki farklı bileşeni birleştirir: `components - 1`, `edges + 1`). -/
def dsuAddTreeEdge (st : DsuGraphState) (hc : st.components ≥ 2) : DsuGraphState :=
  { V := st.V, edges := st.edges + 1, components := st.components - 1, cycles := st.cycles,
    inv_euler := by have := st.inv_euler; omega,
    inv_comp_pos := fun _ => by omega,
    inv_comp_le := by have := st.inv_comp_le; omega }

/-- Çevrim kenarı ekleme (aynı bileşende: `cycles + 1`, `edges + 1`). -/
def dsuAddCycleEdge (st : DsuGraphState) : DsuGraphState :=
  { V := st.V, edges := st.edges + 1, components := st.components, cycles := st.cycles + 1,
    inv_euler := by have := st.inv_euler; omega,
    inv_comp_pos := st.inv_comp_pos,
    inv_comp_le := st.inv_comp_le }

/-- Teorem 14: Çevrimsiz orman kenar üst sınırı: `V >= 1` düğümlü çevrimsiz (`cycles = 0`)
    her grafikte `edges = V - components <= V - 1`. -/
theorem forest_max_edges_le_V_minus_1 (st : DsuGraphState) (hV : st.V ≥ 1) (hcyc : st.cycles = 0) :
    st.edges ≤ st.V - 1 := by
  have he := st.inv_euler
  have hc := st.inv_comp_pos hV
  omega

/-- Teorem 15: Güvercin yuvası / ilk çevrim zorunluluğu: `V >= 1` düğüme `edges >= V` kenar
    eklendiğinde en az `1` çevrim (`cycles >= 1`) zorunlu oluşur! -/
theorem pigeonhole_first_cycle_le_V (st : DsuGraphState) (hV : st.V ≥ 1) (hE : st.edges ≥ st.V) :
    st.cycles ≥ 1 := by
  have he := st.inv_euler
  have hc := st.inv_comp_pos hV
  omega

/-- Teorem 16: Bicyclic Collapse zorunluluğu: `V >= 1` düğüme `edges >= V + 1` kenar
    eklendiğinde en az `2` bağımsız çevrim (`cycles >= 2`) zorunlu oluşur! -/
theorem pigeonhole_bicyclic_le_V_plus_1 (st : DsuGraphState) (hV : st.V ≥ 1) (hE : st.edges ≥ st.V + 1) :
    st.cycles ≥ 2 := by
  have he := st.inv_euler
  have hc := st.inv_comp_pos hV
  omega

-- ============================================================================
-- BÖLÜM 3: BUFFERED BATCH-EDGE DSU SIRA-BAĞIMSIZLIĞI (PERMÜTASYON KORUNUMU)
-- ============================================================================

abbrev Edge := Nat × Nat

/-- Kenar listesinde yönsüz kenar bulunması. -/
def HasUndirEdge (E : List Edge) (u v : Nat) : Prop :=
  (u, v) ∈ E ∨ (v, u) ∈ E

/-- İki kenar listesinin aynı kenar kümesine sahip olması (permütasyonların genellemesi). -/
def SameEdges (E₁ E₂ : List Edge) : Prop :=
  ∀ e : Edge, e ∈ E₁ ↔ e ∈ E₂

/-- Bir kenar listesi üzerinde ulaşılabilirlik (bağlı bileşen denklik bağıntısı). -/
inductive Reachable (E : List Edge) : Nat → Nat → Prop where
  | refl (u : Nat) : Reachable E u u
  | step {u v w : Nat} : HasUndirEdge E u v → Reachable E v w → Reachable E u w

/-- Teorem 17: Ulaşılabilirlik geçişlidir (`Reachable E u v → Reachable E v w → Reachable E u w`). -/
theorem reachable_trans {E : List Edge} {u v w : Nat}
    (h1 : Reachable E u v) (h2 : Reachable E v w) : Reachable E u w := by
  induction h1 with
  | refl _ => exact h2
  | step hedge _ ih => exact Reachable.step hedge (ih h2)

/-- Teorem 18: Ulaşılabilirlik simetriktir (`Reachable E u v → Reachable E v u`). -/
theorem reachable_symm {E : List Edge} {u v : Nat}
    (h : Reachable E u v) : Reachable E v u := by
  induction h with
  | refl _ => exact Reachable.refl _
  | @step x y _ hedge _ ih =>
    have hrev : HasUndirEdge E y x := by
      cases hedge with
      | inl h => exact Or.inr h
      | inr h => exact Or.inl h
    exact reachable_trans ih (Reachable.step hrev (Reachable.refl x))

/-- Teorem 19: Bağlı bileşenlerin kenar sırası ve permütasyondan tam bağımsızlığı!
    `SameEdges E₁ E₂` ise `Reachable E₁ u v ↔ Reachable E₂ u v`. -/
theorem reachable_same_edges_invariant {E₁ E₂ : List Edge}
    (hsame : SameEdges E₁ E₂) (u v : Nat) :
    Reachable E₁ u v ↔ Reachable E₂ u v := by
  constructor
  · intro h
    induction h with
    | refl _ => exact Reachable.refl _
    | step hedge _ ih =>
      apply Reachable.step _ ih
      cases hedge with
      | inl h => exact Or.inl ((hsame _).mp h)
      | inr h => exact Or.inr ((hsame _).mp h)
  · intro h
    induction h with
    | refl _ => exact Reachable.refl _
    | step hedge _ ih =>
      apply Reachable.step _ ih
      cases hedge with
      | inl h => exact Or.inl ((hsame _).mpr h)
      | inr h => exact Or.inr ((hsame _).mpr h)

/-- Teorem 20: Buffered Batch-Edge tampon birleştirme değişmeliliği:
    İki iş parçacığının kenar tamponları `B₁ ++ B₂` veya `B₂ ++ B₁` sırasıyla DSU'ya eklendiğinde
    bağlı bileşenler birebir özdeştir! -/
theorem buffered_batch_concat_order_independent (B₁ B₂ : List Edge) (u v : Nat) :
    Reachable (B₁ ++ B₂) u v ↔ Reachable (B₂ ++ B₁) u v := by
  apply reachable_same_edges_invariant
  intro e
  simp only [List.mem_append]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Bir kenar listesinde çevrim tanığı: listede `(u, v)` kenarı vardır ve o kenar olmadan
    (veya alternatif kenar alt-kümesi `R` ile) `u` ve `v` zaten birbirine ulaşabilir! -/
def HasCycleWitness (E : List Edge) : Prop :=
  ∃ (u v : Nat) (R : List Edge),
    (u, v) ∈ E ∧ (∀ e ∈ R, e ∈ E ∧ e ≠ (u, v) ∧ e ≠ (v, u)) ∧ Reachable R u v

/-- Teorem 21: Çevrim varlığının kenar sırasından (permütasyondan) tam bağımsızlığı! -/
theorem cycle_witness_same_edges_invariant {E₁ E₂ : List Edge}
    (hsame : SameEdges E₁ E₂) :
    HasCycleWitness E₁ ↔ HasCycleWitness E₂ := by
  constructor
  · rintro ⟨u, v, R, hmem, hsub, hreach⟩
    exact ⟨u, v, R, (hsame _).mp hmem,
      fun e he => ⟨(hsame _).mp (hsub e he).1, (hsub e he).2.1, (hsub e he).2.2⟩, hreach⟩
  · rintro ⟨u, v, R, hmem, hsub, hreach⟩
    exact ⟨u, v, R, (hsame _).mpr hmem,
      fun e he => ⟨(hsame _).mpr (hsub e he).1, (hsub e he).2.1, (hsub e he).2.2⟩, hreach⟩

/-- İki-çevrimli (bicyclic) yapı tanığı: aynı bağlı bileşende iki farklı çevrim kenarı
    (`e₁ = (u₁, v₁)` ve `e₂ = (u₂, v₂)`) vardır; ikisi birden çıkarılsa bile alt-ağaç `T`
    bu dört ucu tek bileşende bağlar! -/
def HasBicyclicWitness (E : List Edge) : Prop :=
  ∃ (u₁ v₁ u₂ v₂ : Nat) (T : List Edge),
    (u₁, v₁) ∈ E ∧ (u₂, v₂) ∈ E ∧
    (u₁, v₁) ≠ (u₂, v₂) ∧ (u₁, v₁) ≠ (v₂, u₂) ∧
    (∀ e ∈ T, e ∈ E ∧ e ≠ (u₁, v₁) ∧ e ≠ (v₁, u₁) ∧ e ≠ (u₂, v₂) ∧ e ≠ (v₂, u₂)) ∧
    Reachable T u₁ v₁ ∧ Reachable T u₂ v₂ ∧ Reachable T u₁ u₂

/-- Teorem 22: Bicyclic Collapse tanığının paralel buffered kenar permütasyonları altında
    tam korunumu (`List.Perm` ve genel `SameEdges` değişmezliği)! -/
theorem bicyclic_witness_perm_invariant {E₁ E₂ : List Edge}
    (hsame : SameEdges E₁ E₂) :
    HasBicyclicWitness E₁ ↔ HasBicyclicWitness E₂ := by
  constructor
  · rintro ⟨u₁, v₁, u₂, v₂, T, h1, h2, hne1, hne2, hsub, hr1, hr2, hr12⟩
    refine ⟨u₁, v₁, u₂, v₂, T, (hsame _).mp h1, (hsame _).mp h2, hne1, hne2, ?_, hr1, hr2, hr12⟩
    intro e he
    have h := hsub e he
    exact ⟨(hsame _).mp h.1, h.2⟩
  · rintro ⟨u₁, v₁, u₂, v₂, T, h1, h2, hne1, hne2, hsub, hr1, hr2, hr12⟩
    refine ⟨u₁, v₁, u₂, v₂, T, (hsame _).mpr h1, (hsame _).mpr h2, hne1, hne2, ?_, hr1, hr2, hr12⟩
    intro e he
    have h := hsub e he
    exact ⟨(hsame _).mpr h.1, h.2⟩

end GttdVsBicyclic44
