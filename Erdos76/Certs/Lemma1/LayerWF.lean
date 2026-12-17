module

public import Erdos76.Lemma1RangeProps
public import Erdos76.Certs.Lemma1.Layers

@[expose] public section

namespace Erdos76.Certs.Lemma1

open Erdos76.CertStream Erdos76.Lemma1Checker

set_option maxRecDepth 200000

theorem layer0_get0 : layer0.get? 0 = some 0 := rfl

kernel_bool_true wf_r0_c0 : checkLayerRangeWF 0 layer0 1 0
theorem layer0_wf : LayerRangeWF 0 layer0 0 1 := (layerRangeWF_of_check wf_r0_c0)

kernel_bool_true wf_r1_c0 : checkLayerRangeWF 1 layer1 1 0
theorem layer1_wf : LayerRangeWF 1 layer1 0 1 := (layerRangeWF_of_check wf_r1_c0)

kernel_bool_true wf_r2_c0 : checkLayerRangeWF 2 layer2 2 0
theorem layer2_wf : LayerRangeWF 2 layer2 0 2 := (layerRangeWF_of_check wf_r2_c0)

kernel_bool_true wf_r3_c0 : checkLayerRangeWF 3 layer3 5 0
theorem layer3_wf : LayerRangeWF 3 layer3 0 5 := (layerRangeWF_of_check wf_r3_c0)

kernel_bool_true wf_r4_c0 : checkLayerRangeWF 4 layer4 11 0
theorem layer4_wf : LayerRangeWF 4 layer4 0 11 := (layerRangeWF_of_check wf_r4_c0)

kernel_bool_true wf_r5_c0 : checkLayerRangeWF 5 layer5 26 0
theorem layer5_wf : LayerRangeWF 5 layer5 0 26 := (layerRangeWF_of_check wf_r5_c0)

kernel_bool_true wf_r6_c0 : checkLayerRangeWF 6 layer6 68 0
theorem layer6_wf : LayerRangeWF 6 layer6 0 68 := (layerRangeWF_of_check wf_r6_c0)

kernel_bool_true wf_r7_c0 : checkLayerRangeWF 7 layer7 175 0
theorem layer7_wf : LayerRangeWF 7 layer7 0 175 := (layerRangeWF_of_check wf_r7_c0)

kernel_bool_true wf_r8_c0 : checkLayerRangeWF 8 layer8 485 0
theorem layer8_wf : LayerRangeWF 8 layer8 0 485 := (layerRangeWF_of_check wf_r8_c0)

kernel_bool_true wf_r9_c0 : checkLayerRangeWF 9 layer9 1405 0
theorem layer9_wf : LayerRangeWF 9 layer9 0 1405 := (layerRangeWF_of_check wf_r9_c0)

kernel_bool_true wf_r10_c0 : checkLayerRangeWF 10 layer10 2000 0
kernel_bool_true wf_r10_c1 : checkLayerRangeWF 10 layer10 2000 2000
kernel_bool_true wf_r10_c2 : checkLayerRangeWF 10 layer10 191 4000
theorem layer10_wf : LayerRangeWF 10 layer10 0 4191 := (LayerRangeWF.join (LayerRangeWF.join (layerRangeWF_of_check wf_r10_c0) (layerRangeWF_of_check wf_r10_c1)) (layerRangeWF_of_check wf_r10_c2))

kernel_bool_true wf_r11_c0 : checkLayerRangeWF 11 layer11 2000 0
kernel_bool_true wf_r11_c1 : checkLayerRangeWF 11 layer11 2000 2000
kernel_bool_true wf_r11_c2 : checkLayerRangeWF 11 layer11 2000 4000
kernel_bool_true wf_r11_c3 : checkLayerRangeWF 11 layer11 2000 6000
kernel_bool_true wf_r11_c4 : checkLayerRangeWF 11 layer11 2000 8000
kernel_bool_true wf_r11_c5 : checkLayerRangeWF 11 layer11 2000 10000
kernel_bool_true wf_r11_c6 : checkLayerRangeWF 11 layer11 763 12000
theorem layer11_wf : LayerRangeWF 11 layer11 0 12763 := (LayerRangeWF.join (LayerRangeWF.join (LayerRangeWF.join (layerRangeWF_of_check wf_r11_c0) (layerRangeWF_of_check wf_r11_c1)) (LayerRangeWF.join (layerRangeWF_of_check wf_r11_c2) (layerRangeWF_of_check wf_r11_c3))) (LayerRangeWF.join (LayerRangeWF.join (layerRangeWF_of_check wf_r11_c4) (layerRangeWF_of_check wf_r11_c5)) (layerRangeWF_of_check wf_r11_c6)))

kernel_bool_true wf_r12_c0 : checkLayerRangeWF 12 layer12 2000 0
kernel_bool_true wf_r12_c1 : checkLayerRangeWF 12 layer12 2000 2000
kernel_bool_true wf_r12_c2 : checkLayerRangeWF 12 layer12 2000 4000
kernel_bool_true wf_r12_c3 : checkLayerRangeWF 12 layer12 2000 6000
kernel_bool_true wf_r12_c4 : checkLayerRangeWF 12 layer12 2000 8000
kernel_bool_true wf_r12_c5 : checkLayerRangeWF 12 layer12 2000 10000
kernel_bool_true wf_r12_c6 : checkLayerRangeWF 12 layer12 2000 12000
kernel_bool_true wf_r12_c7 : checkLayerRangeWF 12 layer12 2000 14000
kernel_bool_true wf_r12_c8 : checkLayerRangeWF 12 layer12 2000 16000
kernel_bool_true wf_r12_c9 : checkLayerRangeWF 12 layer12 2000 18000
kernel_bool_true wf_r12_c10 : checkLayerRangeWF 12 layer12 2000 20000
kernel_bool_true wf_r12_c11 : checkLayerRangeWF 12 layer12 2000 22000
kernel_bool_true wf_r12_c12 : checkLayerRangeWF 12 layer12 2000 24000
kernel_bool_true wf_r12_c13 : checkLayerRangeWF 12 layer12 2000 26000
kernel_bool_true wf_r12_c14 : checkLayerRangeWF 12 layer12 2000 28000
kernel_bool_true wf_r12_c15 : checkLayerRangeWF 12 layer12 2000 30000
kernel_bool_true wf_r12_c16 : checkLayerRangeWF 12 layer12 2000 32000
kernel_bool_true wf_r12_c17 : checkLayerRangeWF 12 layer12 1271 34000
theorem layer12_wf : LayerRangeWF 12 layer12 0 35271 := (LayerRangeWF.join (LayerRangeWF.join (LayerRangeWF.join (LayerRangeWF.join (LayerRangeWF.join (layerRangeWF_of_check wf_r12_c0) (layerRangeWF_of_check wf_r12_c1)) (LayerRangeWF.join (layerRangeWF_of_check wf_r12_c2) (layerRangeWF_of_check wf_r12_c3))) (LayerRangeWF.join (LayerRangeWF.join (layerRangeWF_of_check wf_r12_c4) (layerRangeWF_of_check wf_r12_c5)) (LayerRangeWF.join (layerRangeWF_of_check wf_r12_c6) (layerRangeWF_of_check wf_r12_c7)))) (LayerRangeWF.join (LayerRangeWF.join (LayerRangeWF.join (layerRangeWF_of_check wf_r12_c8) (layerRangeWF_of_check wf_r12_c9)) (LayerRangeWF.join (layerRangeWF_of_check wf_r12_c10) (layerRangeWF_of_check wf_r12_c11))) (LayerRangeWF.join (LayerRangeWF.join (layerRangeWF_of_check wf_r12_c12) (layerRangeWF_of_check wf_r12_c13)) (LayerRangeWF.join (layerRangeWF_of_check wf_r12_c14) (layerRangeWF_of_check wf_r12_c15))))) (LayerRangeWF.join (layerRangeWF_of_check wf_r12_c16) (layerRangeWF_of_check wf_r12_c17)))

kernel_bool_true wf_r13_c0 : checkLayerRangeWF 13 layer13 2000 0
kernel_bool_true wf_r13_c1 : checkLayerRangeWF 13 layer13 2000 2000
kernel_bool_true wf_r13_c2 : checkLayerRangeWF 13 layer13 2000 4000
kernel_bool_true wf_r13_c3 : checkLayerRangeWF 13 layer13 2000 6000
kernel_bool_true wf_r13_c4 : checkLayerRangeWF 13 layer13 235 8000
theorem layer13_wf : LayerRangeWF 13 layer13 0 8235 := (LayerRangeWF.join (LayerRangeWF.join (LayerRangeWF.join (layerRangeWF_of_check wf_r13_c0) (layerRangeWF_of_check wf_r13_c1)) (LayerRangeWF.join (layerRangeWF_of_check wf_r13_c2) (layerRangeWF_of_check wf_r13_c3))) (layerRangeWF_of_check wf_r13_c4))

end Erdos76.Certs.Lemma1
